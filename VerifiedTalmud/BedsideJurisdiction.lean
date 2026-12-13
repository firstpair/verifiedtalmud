import VerifiedTalmud.Catalog

namespace Talmud.BedsideJurisdiction
open Catalog
set_option autoImplicit false

def mayJudge (p : Person) (n : Nat) (d w : Prop) := p=«rav-chisda» ∧ (n=3 ∧ d ∧ ¬w)

theorem difference (n : Nat) (w : Prop) : (mayJudge «rav-chisda» n True w ∧ ¬mayJudge «rav-chisda» n False w) ↔ n=3 ∧ ¬w := by
  unfold mayJudge at *
  grind

theorem barrier (n : Nat) (d w : Prop) (h : ¬mayJudge «rav-chisda» n d w) (x : n=3) : ¬d ∨ w := by
  unfold mayJudge at *
  grind

end Talmud.BedsideJurisdiction
