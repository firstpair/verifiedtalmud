import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 42a:12-13. In the alternate report Rabbi Yose bars additions to a court of twenty-three as to one of seventy-one.
MODEL: Track the extra seats needed by a contrasting proposal to enlarge the smaller panel in pairs.
-/
namespace Talmud.PanelExpansion
open Catalog

def test (v : Person) (start pairs : Nat) := v=«rabbi-yose-b-chalafta» ∧ (start=23 ∨ start=71) ∧ pairs=0

theorem contrast (p : Nat) :
    23+2*p=71 ↔ p=24 ∧ ¬test «rabbi-yose-b-chalafta» 23 p := by
  simp [test] at * <;> omega

theorem reachable (p : Nat) (h : test «rabbi-yose-b-chalafta» 23 p) :
    ¬test «rabbi-yose-b-chalafta» (23+2*p) 1 ∧ 23+2*p<71 := by
  simp [test] at * <;> omega

end Talmud.PanelExpansion
