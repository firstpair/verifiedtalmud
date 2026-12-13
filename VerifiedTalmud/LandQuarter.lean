import VerifiedTalmud.Catalog

namespace Talmud.LandQuarter
open Catalog

/- SOURCE: Gittin 58b:15.
MODELING: Rabbi's court after twelve months. Assume a divisible base measured uniformly and a one-quarter share of that base, with payment form held fixed. -/

def division (p : Person) (months : Nat) (base : Nat) (owner : Nat) (retained : Nat) (firstBuyer : Prop) := p=rabi ∧ 12≤months ∧ firstBuyer ∧ 4*owner=base ∧ retained+owner=base

theorem netRatio (months : Nat) (base : Nat) (owner : Nat) (retained : Nat) (firstBuyer : Prop) : division rabi months base owner retained firstBuyer → retained=3*owner := by
  unfold division at *
  grind

theorem boundaryOfAcquisition (months : Nat) (base : Nat) (owner : Nat) (retained : Nat) (firstBuyer : Prop) : division rabi (months+1) base owner retained firstBuyer → ¬division rabi months base owner retained firstBuyer → months=11 := by
  unfold division at *
  grind

end Talmud.LandQuarter
