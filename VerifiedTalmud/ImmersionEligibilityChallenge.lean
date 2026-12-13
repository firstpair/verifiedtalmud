import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:5:3. Rabbi Hiyya’s permission after immersion is contrasted with a classification as illicit intercourse.
MODEL: Restrict to the specified wives and presume all unrelated requirements met. Test the competing classification under assumptions that it reaches this case and would bar eating.
-/
namespace Talmud.ImmersionEligibilityChallenge
open Catalog

def test (v : Person) (i m e : Prop) := v=«rabbi-chiyya» ∧ ((i → e) ∧ (m → ¬e))

theorem criterion (i m : Prop) :
    (∃ e, test «rabbi-chiyya» i m e) ↔ ¬(i ∧ m) := by
  constructor
  · simp [test] <;> grind
  · intro h
    exact ⟨i, rfl, id, by grind⟩

theorem boundary (i m e : Prop) (h : test «rabbi-chiyya» i m e) :
    test «rabbi-chiyya» i m (¬e) ↔ ¬i ∧ ¬m := by
  simp [test] at * <;> grind

end Talmud.ImmersionEligibilityChallenge
