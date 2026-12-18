import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 31a:12. Compare the times of presenting arguments and of the opponent arriving, allowing simultaneous arrival. Leave the numbered Kahana identity open. Compare the verb for accepting with the causative reading for inducing acceptance. -/
namespace Talmud.TwoReadingsAgainstAnEarlyHearing
open Catalog

def words : List String := ["מנין", "לבעל", "דין", "שלא", "יטעים", "דבריו", "לדיין", "קודם", "שיבא", "בעל", "דין", "חבירו", "ת\"ל", "מדבר", "שקר", "תרחק", "רב", "כהנא", "מתני", "(שמות", "כ,", "ז)", "מלא", "תשא", "לא", "תשיא"]

abbrev premature (presentation opponentArrival : Nat) := presentation < opponentArrival


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 16).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (p a : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (((words.drop 3).take 9 = ["שלא", "יטעים", "דבריו", "לדיין", "קודם", "שיבא", "בעל", "דין", "חבירו"]) ∧
    (¬ premature p a ↔ a ≤ p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold premature; omega

theorem consequence  :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (((words.drop 16).take 3 = ["רב", "כהנא", "מתני"] ∧
     (words.drop 22).take 4 = ["מלא", "תשא", "לא", "תשיא"]) ∧
    (("תשא" : String) ≠ "תשיא" ∧ "תש" ++ "יא" = "תשיא")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsAgainstAnEarlyHearing
