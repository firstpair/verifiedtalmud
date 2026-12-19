import VerifiedTalmud.Catalog
/-! 50a:23. The judicial warning and the following question have different attributions. Only the introduction of the second teaching is on this side. -/
namespace Talmud.JusticeAndAlternativeReport
open Catalog

def words : List String := ["אמר", "ר'", "חנינא", "כל", "האומר", "הקב\"ה", "ותרן", "הוא", "יותרו", "חייו", "שנאמר", "(דברים", "לב,", "ד)", "הצור", "תמים", "פעלו", "כי", "כל", "דרכיו", "משפט", "א\"ר", "חנא", "ואיתימא", "ר'", "שמואל", "בר", "נחמני", "מאי", "דכתיב"]

def warningSpeaker (p : Person) := decide (p = «rabbi-chanina-b-chama»)
def questionCandidate (p : Person) := decide (p = «rav-chana» ∨ p = «rabbi-shmuel-b-nahmani»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "חנינא"]) else
  if p = «rav-chana» then decide ((words.drop 21).take 2 = ["א\"ר", "חנא"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 24).take 4 = ["ר'", "שמואל", "בר", "נחמני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 7 = ["כל", "האומר", "הקב\"ה", "ותרן", "הוא", "יותרו", "חייו"] ∧
     (words.drop 17).take 4 = ["כי", "כל", "דרכיו", "משפט"]) ∧
    (warningSpeaker «rabbi-chanina-b-chama» = true ∧ questionCandidate «rabbi-chanina-b-chama» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chana» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 21).take 9 = ["א\"ר", "חנא", "ואיתימא", "ר'", "שמואל", "בר", "נחמני", "מאי", "דכתיב"]) ∧
    (questionCandidate «rav-chana» = true ∧ questionCandidate «rabbi-shmuel-b-nahmani» = true ∧ «rav-chana» ≠ «rabbi-shmuel-b-nahmani») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JusticeAndAlternativeReport
