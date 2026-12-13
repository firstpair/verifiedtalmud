import VerifiedTalmud.Catalog

namespace Talmud.RevelationGap
open Catalog
set_option autoImplicit false

def calendar (p : Person) (r a : Nat) := p=«rabbi-yose-b-chalafta» ∧ r=7 ∧ a=7

theorem ascent (r a : Nat) (h : calendar «rabbi-yose-b-chalafta» r a) : a=r ∧ 6<a ∧ a-6=1 := by
  unfold calendar at *
  grind

theorem test (r a x : Nat) (h : calendar «rabbi-yose-b-chalafta» r a) (k : x=6 ∨ x=7) : (x=r ↔ a-x=0) ∧ (x≠r ↔ a-x=1) := by
  unfold calendar at *
  grind

end Talmud.RevelationGap
