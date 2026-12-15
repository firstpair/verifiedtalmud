import VerifiedTalmud.Catalog
import VerifiedTalmud.LevitesAnswerInTheVoiceOfMoses
/-! 32a:7. Take Hebrew for the Levites as given. Vary the comparison of the two answering formulas. Test only this derivation of Hebrew for the first fruits declaration. -/
namespace Talmud.LanguageOfFirstFruitRecitation
open Catalog

def words : List String := ["מקרא", "ביכורים", "כיצד", "(דברים", "כו,", "ה)", "וענית", "ואמרת", "לפני", "ה'", "אלהיך", "ולהלן", "הוא", "אומר", "(דברים", "כז,", "יד)", "וענו", "הלוים", "ואמרו", "מה", "להלן", "בלשון", "הקודש", "אף", "כאן", "בלשון", "הקודש"]

abbrev inferredHebrew (answerLink levitesHebrew : Bool) := answerLink && levitesHebrew

abbrev parallelWords := (words.drop 0).take 20

theorem textualCase (a : Bool) :
    ((words.drop 6).take 5 = ["וענית", "ואמרת", "לפני", "ה'", "אלהיך"] ∧
     (words.drop 17).take 3 = ["וענו", "הלוים", "ואמרו"] ∧
     parallelWords = ((Talmud.LevitesAnswerInTheVoiceOfMoses.paragraph13).drop 9).take 20) ∧
    (inferredHebrew a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h : Bool) :
    ((words.drop 20).take 8 = ["מה", "להלן", "בלשון", "הקודש", "אף", "כאן", "בלשון", "הקודש"]) ∧
    (inferredHebrew true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LanguageOfFirstFruitRecitation
