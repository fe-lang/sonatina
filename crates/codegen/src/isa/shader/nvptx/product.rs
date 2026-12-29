//! Recover the halves of a widening multiply from the portable radix-2^16
//! expansion. Match actual SSA dependencies, never helper or parameter names.
//! Every operand has already been lowered, including checks and effects.
use super::{E, Function, Handle, Literal, Op};

type X = Handle<E>;
struct Pattern<'a>(&'a Function);

pub(super) enum Product {
    Low(X, X),
    High(X, X),
    HighConstant(X, u32),
}

impl Pattern<'_> {
    fn binary(&self, id: X, wanted: Op) -> Option<(X, X)> {
        match self.0.expressions[id] {
            E::Binary { op, left, right } if op == wanted => Some((left, right)),
            _ => None,
        }
    }
    fn literal(&self, id: X) -> Option<u32> {
        match self.0.expressions[id] {
            E::Literal(Literal::U32(n)) => Some(n),
            _ => None,
        }
    }
    fn imm(&self, id: X, op: Op, n: u32) -> Option<X> {
        let (a, b) = self.binary(id, op)?;
        (self.literal(b)? == n).then_some(a)
    }
    fn lo(&self, id: X) -> Option<X> {
        self.imm(id, Op::And, 65535)
    }
    fn hi(&self, id: X) -> Option<X> {
        self.imm(id, Op::ShiftRight, 16)
    }

    // mid = hi(p00) + lo(p01) + lo(p10). Reconstruct both operands
    // and check all four limb identities, including cross-term order.
    fn middle(&self, mid: X) -> Option<[X; 7]> {
        let (partial, c) = self.binary(mid, Op::Add)?;
        let (a, b) = self.binary(partial, Op::Add)?;
        let (p00, p01, p10) = (self.hi(a)?, self.lo(b)?, self.lo(c)?);
        let (x0, y0) = self.binary(p00, Op::Multiply)?;
        let (x, y) = (self.lo(x0)?, self.lo(y0)?);
        let (left, y1) = self.binary(p01, Op::Multiply)?;
        let (x1, right) = self.binary(p10, Op::Multiply)?;
        (left == x0 && right == y0 && self.hi(x1)? == x && self.hi(y1)? == y)
            .then_some([x, y, x1, y1, p00, p01, p10])
    }
    fn low(&self, id: X) -> Option<Product> {
        let (base, upper) = self.binary(id, Op::InclusiveOr)?;
        let [x, y, _, _, p00, _, _] = self.middle(self.imm(upper, Op::ShiftLeft, 16)?)?;
        (self.lo(base)? == p00).then_some(Product::Low(x, y))
    }
    fn high(&self, id: X) -> Option<Product> {
        let (cross, carry) = self.binary(id, Op::Add)?;
        let [x, y, x1, y1, _, p01, p10] = self.middle(self.hi(carry)?)?;
        let (head, b) = self.binary(cross, Op::Add)?;
        let (p11, a) = self.binary(head, Op::Add)?;
        let halves = (self.hi(a)?, self.hi(b)?);
        (self.binary(p11, Op::Multiply)? == (x1, y1)
            && (halves == (p01, p10) || halves == (p10, p01)))
            .then_some(Product::High(x, y))
    }
    // When the low digit of the constant is one, p00=x0, p10=x1,
    // hi(p10)=0 and lo(p10)=x1. The remaining multiplier must fit a digit.
    fn constant(&self, id: X) -> Option<Product> {
        let (head, carry) = self.binary(id, Op::Add)?;
        let (p11, upper) = self.binary(head, Op::Add)?;
        let (partial, x1) = self.binary(self.hi(carry)?, Op::Add)?;
        let (a, b) = self.binary(partial, Op::Add)?;
        let x0 = self.hi(a)?;
        let x = self.lo(x0)?;
        let p01 = self.lo(b)?;
        let (left, factor) = self.binary(p01, Op::Multiply)?;
        let k = self.literal(factor)?;
        let (right, other) = self.binary(p11, Op::Multiply)?;
        (k <= 65535
            && self.literal(other)? == k
            && left == x0
            && right == x1
            && self.hi(x1)? == x
            && self.hi(upper)? == p01)
            .then_some(Product::HighConstant(x, (k << 16) | 1))
    }
}

pub(super) fn recognize(f: &Function, id: X) -> Option<Product> {
    let p = Pattern(f);
    p.low(id).or_else(|| p.high(id)).or_else(|| p.constant(id))
}
