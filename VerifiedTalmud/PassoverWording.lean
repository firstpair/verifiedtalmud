import VerifiedTalmud.Catalog

namespace Talmud.PassoverWording
open Catalog
set_option autoImplicit false

def cutoff (m u t : Nat) (a : Prop) := ((a ∧ u<t) ∨ (¬a ∧ m<t))

theorem difference (m u t : Nat)  : (cutoff m u t False ∧ ¬cutoff m u t True) ↔ m<t ∧ t≤u := by
  unfold cutoff at *
  grind

theorem coincide (m u t : Nat) (x : m≤u) : (cutoff m u t True ↔ cutoff m u t False) ↔ u<t ∨ t≤m := by
  unfold cutoff at *
  grind

end Talmud.PassoverWording
