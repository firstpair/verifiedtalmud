import VerifiedTalmud.Catalog
/-! 30a:5. Number sons as generation one and grandchildren as two. This particular baraita restricts the direct teaching obligation and explains the wider verse by attributed credit. Assume the son has been taught. For any proposed positive final generation, the next is still within the stated credit while outside the direct duty in this interpretation. -/
namespace Talmud.DirectTeachingAndCreditAcrossGenerations
open Catalog

def words : List String := ["ואבי", "אביו", "מי", "מיחייב", "והתניא", "(דברים", "יא,", "יט)", "ולמדתם", "אותם", "את", "בניכם", "ולא", "בני", "בניכם", "ומה", "אני", "מקיים", "(דברים", "ד,", "ט)", "והודעתם", "לבניך", "ולבני", "בניך", "לומר", "לך", "שכל", "המלמד", "את", "בנו", "תורה", "מעלה", "עליו", "הכתוב", "כאילו", "למדו", "לו", "ולבנו", "ולבן", "בנו", "עד", "סוף", "כל", "הדורות"]

abbrev duty174 (generation : Nat) := generation = 1
abbrev credit174 (generation : Nat) := 1 ≤ generation

theorem textualCase (g : Nat) :
    ((words.drop 8).take 7 = ["ולמדתם", "אותם", "את", "בניכם", "ולא", "בני", "בניכם"] ∧
     (words.drop 21).take 4 = ["והודעתם", "לבניך", "ולבני", "בניך"]) ∧
    ((credit174 g ∧ ¬ duty174 g) ↔ 2 ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold credit174 duty174
  omega

theorem consequence (g : Nat) :
    ((words.drop 27).take 5 = ["שכל", "המלמד", "את", "בנו", "תורה"] ∧
     (words.drop 41).take 4 = ["עד", "סוף", "כל", "הדורות"]) ∧
    (credit174 g → credit174 (g+1) ∧ ¬ duty174 (g+1)) := by
  refine ⟨by decide, ?_⟩
  unfold credit174 duty174
  omega

end Talmud.DirectTeachingAndCreditAcrossGenerations
