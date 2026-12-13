import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 94b:10-11. Rav’s school and the explanation of Shmuel posit different roof conditions at a corner breach.
MODEL: Compare the geometric hypotheses only. For Shmuel take four as the minimum setback in handbreadths, holding the other roof features fixed.
-/
namespace Talmud.RoofCornerCompetingReadings
open Catalog

def test (v : Person) (c i : Prop) (d : Nat) := c ∧ (v=«rav» ∧ i ∨ v=«shmuel-(amora)» ∧ 4≤d)

theorem criterion (c i : Prop) (d : Nat) :
    (test «rav» c i d ↔ test «shmuel-(amora)» c i d) ↔ ¬c ∨ (i ↔ 4≤d) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (c i : Prop) (d : Nat) (q : test «rav» c i d) :
    ¬test «shmuel-(amora)» c i d ∧ test «shmuel-(amora)» c i (d+1) ↔ d=3 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.RoofCornerCompetingReadings
