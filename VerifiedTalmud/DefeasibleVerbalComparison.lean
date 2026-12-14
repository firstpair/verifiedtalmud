import VerifiedTalmud.Catalog

namespace Talmud.DefeasibleVerbalComparison
open Catalog
set_option autoImplicit false

def applies (v m : Prop) := (v ∧ ¬m)

theorem overridden (v m : Prop) (h : v) : (¬applies v m ↔ m) ∧ applies v False := by
  unfold applies at *
  grind

theorem disagreement (v a b : Prop) (x : applies v a) (y : ¬applies v b) : ¬a ∧ b ∧ v := by
  unfold applies at *
  grind

end Talmud.DefeasibleVerbalComparison
