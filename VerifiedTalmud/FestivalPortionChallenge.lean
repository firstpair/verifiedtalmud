import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 28a:6. Rabbi Hiyya and Rabbi Shimon son of Rabbi weigh portion against portion, prompting objections from both positions.
MODEL: Let m mean scale use and t one of the permitted comparison objects under the restrictive inference from Rabbi Yehuda. Compare compatibility of the reported practice with this inference j or the Sages’ complete exclusion of scale use.
-/
namespace Talmud.FestivalPortionChallenge
open Catalog

def test (v w : Person) (m t j : Prop) := v=«rabbi-chiyya» ∧ w=«rabbi-shimon-b-rabbi» ∧ (¬m ∨ (t ∧ j))

theorem criterion (m t : Prop) :
    ¬test «rabbi-chiyya» «rabbi-shimon-b-rabbi» m t True ∧ ¬test «rabbi-chiyya» «rabbi-shimon-b-rabbi» m t False ↔ m ∧ ¬t := by
  simp [test,«rabbi-chiyya»,«rabbi-shimon-b-rabbi»] at * <;> grind

theorem boundary (m t : Prop) :
    test «rabbi-chiyya» «rabbi-shimon-b-rabbi» m t True ∧ ¬test «rabbi-chiyya» «rabbi-shimon-b-rabbi» m t False ↔ m ∧ t := by
  simp [test,«rabbi-chiyya»,«rabbi-shimon-b-rabbi»] at * <;> grind

end Talmud.FestivalPortionChallenge
