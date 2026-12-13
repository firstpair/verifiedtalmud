import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 30a:7-9. Rabbi Yannai son of Rabbi Yishmael considers someone previously suspected on both counts who undertook both and relapsed on one.
MODEL: Fix that history and generalize closure of suspicion to either direction. Do not apply it to the Mishnah’s ordinary case.
-/
namespace Talmud.RestoredTrust
open Catalog

def test (v : Person) (purity seventh : Prop) := v=«rabbi-yannai-b-yishmael» ∧ (purity ∨ seventh)

theorem closure (p s : Prop) :
    test «rabbi-yannai-b-yishmael» (test «rabbi-yannai-b-yishmael» p s) (test «rabbi-yannai-b-yishmael» s p) ↔ test «rabbi-yannai-b-yishmael» p s := by
  simp [test] at * <;> grind

theorem gain (p s : Prop) :
    (test «rabbi-yannai-b-yishmael» p s ∧ test «rabbi-yannai-b-yishmael» s p ∧ ¬(p ∧ s)) ↔ ¬(p ↔ s) := by
  simp [test] at * <;> grind

end Talmud.RestoredTrust
