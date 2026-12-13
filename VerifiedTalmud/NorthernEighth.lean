import VerifiedTalmud.Catalog

namespace Talmud.NorthernEighth
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 3:3:6.
MODELING: Three rival extents for the northern designation measured in a common divisible heap. These are extents under restriction, not tithe rates. -/

def first (p : Person) (heap : Nat) (half : Nat) := p=rabi ∧ 2*half=heap

def middle (heap : Nat) (quarter : Nat) := 4*quarter=heap

def last (p : Person) (heap : Nat) (eighth : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ 8*eighth=heap

theorem nestedDifferences (heap : Nat) (half : Nat) (quarter : Nat) (eighth : Nat) : first rabi heap half → middle heap quarter → last «rabban-shimon-b-gamliel-(ii)» heap eighth → half-quarter=2*(quarter-eighth) := by
  unfold first middle last at *
  grind

theorem strictOrdering (heap : Nat) (half : Nat) (quarter : Nat) (eighth : Nat) : first rabi heap half → middle heap quarter → last «rabban-shimon-b-gamliel-(ii)» heap eighth → heap>0 → eighth<quarter ∧ quarter<half := by
  unfold first middle last at *
  grind

end Talmud.NorthernEighth
