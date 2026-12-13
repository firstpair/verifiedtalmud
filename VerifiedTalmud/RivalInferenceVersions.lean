import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 11b:19-21. Rabbi Hiyya bar Abba reports Rabbi Yohanan’s dilemma in two versions.
MODEL: Record the force of the inference against the woman herself and against her co-wife. Version one fixes the first, version two denies the second. Leave each open question free.
-/
namespace Talmud.RivalInferenceVersions
open Catalog

def test (v w : Person) (f a b : Prop) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((f → a) ∧ (¬f → ¬b))

theorem criterion (a b : Prop) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» True a b ∧ test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» False a b ↔ a ∧ ¬b := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» True a b ↔ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» False a b) ↔ (a ↔ b) := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RivalInferenceVersions
