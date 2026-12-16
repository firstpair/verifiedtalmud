import VerifiedTalmud.Catalog
/-! 64a:17. Express the two acts as separate prerequisites. Either omission rules out liability. With both prerequisites present the implication permits either liability value. Sufficiency would need a further premise. -/
namespace Talmud.JointPrerequisitesInTheMolekhMishnah
open Catalog

def words : List String := ["מתני׳", "הנותן", "מזרעו", "למולך", "אינו", "חייב", "עד", "שימסור", "למולך", "ויעביר", "באש", "מסר", "למולך", "ולא", "העביר", "באש", "העביר", "באש", "ולא", "מסר", "למולך", "אינו", "חייב", "עד", "שימסור", "למולך", "ויעביר", "באש:"]

abbrev necessary156 (liable first second : Bool) := liable = true → first = true ∧ second = true

theorem textualCase (l : Bool) :
    ((words.drop 11).take 5 = ["מסר", "למולך", "ולא", "העביר", "באש"] ∧
     (words.drop 16).take 7 = ["העביר", "באש", "ולא", "מסר", "למולך", "אינו", "חייב"]) ∧
    ((necessary156 l true false ∧ necessary156 l false true) ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 21).take 7 = ["אינו", "חייב", "עד", "שימסור", "למולך", "ויעביר", "באש:"]) ∧
    (necessary156 l true true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.JointPrerequisitesInTheMolekhMishnah
