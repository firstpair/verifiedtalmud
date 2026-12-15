import VerifiedTalmud.Catalog
/-! 92a:6–7. Compare factual error with the alternative theory that an individual relying on an authoritative ruling remains liable. Represent the force of Rabbi Eliezer’s extra rationale by requiring the distinction between error and ruling to affect liability. -/
namespace Talmud.TheExtraRationaleForTheSinOffering
open Catalog

def paragraph6 : List String := ["ואף", "ר'", "אליעזר", "סבר", "דטעות", "הוא", "דתניא", "ר'", "אליעזר", "אומר", "יקוב", "הדין", "את", "ההר", "ותביא", "חטאת", "שמינה", "אי", "אמרת", "בשלמא", "דטעות", "הוא", "משום", "הכי", "מתיא", "קרבן", "אלא", "אי", "אמרת", "דהוראה", "היא", "אמאי", "מתיא", "קרבן"]
def paragraph7 : List String := ["ודלמא", "קסבר", "ר'", "אליעזר", "יחיד", "שעשה", "בהוראת", "ב\"ד", "חייב", "א\"כ", "מה", "יקוב", "הדין", "את", "ההר:"]

def words : List String := paragraph6 ++ paragraph7
abbrev brings (error liableOnRuling : Bool) := error || liableOnRuling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 3 = ["ותביא", "חטאת", "שמינה"]) ∧
    (brings true false = brings false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 5 = ["יחיד", "שעשה", "בהוראת", "ב\"ד", "חייב"] ∧
     (words.drop 44).take 5 = ["מה", "יקוב", "הדין", "את", "ההר:"]) ∧
    (brings true l ≠ brings false l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheExtraRationaleForTheSinOffering
