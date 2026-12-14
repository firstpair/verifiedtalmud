import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41b:7–8. The baraita gives two names for the expounder; both are named as alternative attributions. The first flag says he has reached that verse, the second that Rabbi Akiva has since taught its meaning. At that verse he withdrew. Rabbi Akiva expounded “et” there to include Torah scholars, so the verse can again be expounded. -/
namespace Talmud.ExpoundingEveryEt
open Catalog

def paragraph7 : List String := ["כדתניא", "שמעון", "העמסוני", "ואמרי", "לה", "נחמיה", "העמסוני", "היה", "דורש", "כל", "אתין", "שבתורה", "כיון", "שהגיע", "(דברים", "ו,", "יג)", "לאת", "ה'", "אלהיך", "תירא", "פירש", "אמרו", "לו", "תלמידיו", "רבי", "כל", "אתין", "שדרשת", "מה", "תהא", "עליהן", "אמר", "להם", "כשם", "שקבלתי", "שכר", "על", "הדרישה", "כך", "קבלתי", "שכר", "על", "הפרישה"]
def paragraph8 : List String := ["עד", "שבא", "ר'", "עקיבא", "ולימד", "את", "ה'", "אלהיך", "תירא", "לרבות", "תלמידי", "חכמים:"]

def words : List String := paragraph7 ++ paragraph8
abbrev expounds (reachedFearVerse akivaTaught : Bool) : Bool := !reachedFearVerse || akivaTaught

def inPassage (p : Person) : Bool :=
  if p = «shimon-haamasoni» then decide ((words.drop 1).take 2 = ["שמעון", "העמסוני"]) else
  if p = «nehemya-haammassoni» then decide ((words.drop 5).take 2 = ["נחמיה", "העמסוני"]) else
  if p = «rabbi-akiva» then decide ((words.drop 47).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-haamasoni» = true ∧
     inPassage «nehemya-haammassoni» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 2 = ["כיון", "שהגיע"]) ∧
    (expounds true false = false ∧ expounds false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-haamasoni» = true ∧
     inPassage «nehemya-haammassoni» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 53).take 3 = ["לרבות", "תלמידי", "חכמים:"]) ∧
    (expounds a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ExpoundingEveryEt
