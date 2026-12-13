import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 4:3:4. The passage contrasts Rabbi Eliezer’s transfer of trust from second tithe to first with Rabbi Yose’s analogy to an addition to first fruits.
MODEL: Distinguish establishing first-tithe trust from avoiding the first-tithe check by an exceptional exemption. Keep other grounds for trust fixed.
-/
namespace Talmud.SpecialTitheExemption
open Catalog

def test (v : Person) (transfer second first exempt : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (first ∨ (transfer ∧ second) ∨ (¬transfer ∧ exempt))

theorem criterion (s f e : Prop) :
    test «rabbi-eliezer-b-hyrcanus» True s f e ∧ test «rabbi-eliezer-b-hyrcanus» False s f e ↔ f ∨ (s ∧ e) := by
  simp [test] at * <;> grind

theorem boundary (s f e : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» True s f e ↔ test «rabbi-eliezer-b-hyrcanus» False s f e) ↔ f ∨ (s ↔ e) := by
  simp [test] at * <;> grind

end Talmud.SpecialTitheExemption
