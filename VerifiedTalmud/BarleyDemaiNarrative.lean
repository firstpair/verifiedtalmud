import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 5:1:7. Rabbi Pinchas ben Yair distinguishes ordinary exemption of animal feed from the donkey’s stricter practice.
MODEL: Follow סערין as barley despite English oats. Compare ordinary preparation and extra separation for demai, without generalizing behavior.
-/
namespace Talmud.BarleyDemaiNarrative
open Catalog

def test (v : Person) (e d s : Prop) := v=«rabbi-pinchas-b-yair» ∧ (e ∧ (s → d))

theorem criterion (e d : Prop) :
    test «rabbi-pinchas-b-yair» e d False ∧ ¬test «rabbi-pinchas-b-yair» e d True ↔ e ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (e d s : Prop) (q : test «rabbi-pinchas-b-yair» e d s) :
    test «rabbi-pinchas-b-yair» e True True ∧ (test «rabbi-pinchas-b-yair» e False s ↔ ¬s) := by
  simp [test] at * <;> grind

end Talmud.BarleyDemaiNarrative
