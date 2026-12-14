import VerifiedTalmud.Catalog

namespace Talmud.LostOfferingReciprocity
open Catalog
set_option autoImplicit false

def share (a b : Nat) (x y : Prop) := ((a<b ∧ x) ∨ (b<a ∧ y))

theorem reciprocal (a b : Nat) : (share a b True True ↔ a≠b) ∧ ¬share a b False False := by
  unfold share at *
  grind

theorem opposite (a b : Nat) (k : a≠b) : (share a b True False ↔ ¬share a b False True) ∧ (share a b True False ↔ a<b) := by
  unfold share at *
  grind

end Talmud.LostOfferingReciprocity
