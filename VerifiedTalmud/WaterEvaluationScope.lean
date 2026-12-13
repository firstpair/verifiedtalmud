import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 47b:13-16. Rabbi Elazar reads Hosea as conditioning the water’s efficacy on scrutiny of one’s own conduct.
MODEL: Combine the preceding expansions to children and unmarried partners as independent disqualifiers with the husband’s misconduct. Treat all other requirements as met.
-/
namespace Talmud.WaterEvaluationScope
open Catalog

def test (v : Person) (h c u z : Prop) := v=«rabbi-elazar-b-pedat» ∧ ((z ↔ ¬h ∧ ¬c ∧ ¬u))

theorem criterion (h c u z : Prop) (q : test «rabbi-elazar-b-pedat» h c u z) (k : ¬h) (t : ¬z) :
    c ∨ u := by
  simp [test] at * <;> grind

theorem boundary (h c u z : Prop) (q : test «rabbi-elazar-b-pedat» h c u z) :
    (¬z ∧ test «rabbi-elazar-b-pedat» False c u True) ↔ h ∧ ¬c ∧ ¬u := by
  simp [test] at * <;> grind

end Talmud.WaterEvaluationScope
