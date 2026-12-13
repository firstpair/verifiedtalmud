import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 41a:5. Rabbi Zeira resolves to hear one teaching from Rav Yehuda before departure despite his teacher’s objection to the journey.
MODEL: Separate the value of the visit from assent to the objection. Model a plan retaining the journey, a lesson sufficient to justify coming, and the prohibition conditional on accepting the teacher’s ruling. No assertion that Zeira actually violated a commandment.
-/
namespace Talmud.ZeiraFinalVisit
open Catalog

def test (v w : Person) (j a l : Prop) := v=«rav-zera» ∧ w=«rav-yehudah-b-yechezkel» ∧ (j ∧ l ∧ (a → ¬j))

theorem criterion (j a l : Prop) (q : test «rav-zera» «rav-yehudah-b-yechezkel» j a l) :
    ¬a ∧ l ∧ ¬test «rav-zera» «rav-yehudah-b-yechezkel» j True l := by
  simp [test,«rav-zera»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (j a : Prop) :
    (∃ l : Prop, test «rav-zera» «rav-yehudah-b-yechezkel» j a l) ↔ j ∧ ¬a := by
  constructor
  · rintro ⟨l,h⟩
    simp [test] at h
    grind
  · intro h
    exact ⟨True, by simp [test] <;> grind⟩

end Talmud.ZeiraFinalVisit
