import VerifiedTalmud.Catalog

namespace Talmud.FineJudgmentTiming
open Catalog
set_option autoImplicit false

def pay (j t : Nat) (l : Prop) := (l ↔ t<j)

theorem split (j t u : Nat) (x : t<u) (a b : Prop) (h : pay j t a) (y : pay j u b) : (a ∧ ¬b ↔ t<j ∧ j≤u) ∧ (b → a) := by
  unfold pay at *
  grind

theorem verdict (j t : Nat) (a : Prop) (x : pay j t a) (h : j≤t) : ¬a ∧ pay t t a := by
  unfold pay at *
  grind

end Talmud.FineJudgmentTiming
