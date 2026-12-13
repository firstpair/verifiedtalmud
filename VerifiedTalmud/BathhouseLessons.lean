import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 33a:7-8. Rabbi Shimon reports teaching two thirds of a third to Bar Kappara or, in another version, Rabbi Shmuel son of Rabbi Yose.
MODEL: Compare the objection from failure to rise with Rabbi’s proposed explanation on the alternate identification. Treat contemplation as a possible excuse without ruling on place.
-/
namespace Talmud.BathhouseLessons
open Catalog

def test (v : Person) (failed pondering excuse : Prop) := (v=«rabbi-shmuel-b-yose» ∧ (excuse ↔ failed ∧ pondering)) ∨ (v=«rabbi-shimon-b-rabbi» ∧ failed ∧ ¬excuse)

theorem criterion (f p e : Prop) :
    test «rabbi-shmuel-b-yose» f p e ∧ test «rabbi-shimon-b-rabbi» f p e ↔ f ∧ ¬p ∧ ¬e := by
  simp [test,«rabbi-shmuel-b-yose»,«rabbi-shimon-b-rabbi»] at * <;> grind

theorem boundary (f p : Prop) :
    (∃ e : Prop, test «rabbi-shmuel-b-yose» f p e ∧ test «rabbi-shimon-b-rabbi» f p e) ↔ f ∧ ¬p := by
  constructor
  · rintro ⟨e,k⟩
    simp [test,«rabbi-shmuel-b-yose»,«rabbi-shimon-b-rabbi»] at * <;> grind
  · intro h
    exact ⟨False,by simp [test,«rabbi-shmuel-b-yose»,«rabbi-shimon-b-rabbi»] at * <;> grind⟩

end Talmud.BathhouseLessons
