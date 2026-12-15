import VerifiedTalmud.Catalog
/-! 25b:23–24. Use Rav Yehuda’s reported presumptions only where the court lacks contrary evidence. Zeira is named to identify his father, the collector who warned the community. Model an individual finding as overriding the default without assigning a judicial verdict to the father. -/
namespace Talmud.PresumptionsForShepherdAndCollector
open Catalog

def paragraph23 : List String := ["א\"ר", "יהודה", "סתם", "רועה", "פסול", "סתם", "גבאי", "כשר"]
def paragraph24 : List String := ["אבוה", "דר'", "זירא", "עבד", "גביותא", "תליסר", "שנין", "כי", "הוה", "אתי", "ריש", "נהרא", "למתא", "כי", "הוה", "חזי", "רבנן", "א\"ל", "(ישעיהו", "כו,", "כ)", "לך", "עמי", "בא", "בחדריך", "כי", "הוה", "חזי", "אינשי", "דמתא", "אמר", "ריש", "נהרא", "אתא", "למתא", "והאידנא", "נכיס", "אבא", "לפום", "ברא", "וברא", "לפום", "אבא"]

def words : List String := paragraph23 ++ paragraph24
abbrev presumedFit (collector : Bool) := collector
abbrev fitAfterReview (collector : Bool) (review : Option Bool) := review.getD (presumedFit collector)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rav-zera» then decide ((words.drop 9).take 2 = ["דר'", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 8 = ["א\"ר", "יהודה", "סתם", "רועה", "פסול", "סתם", "גבאי", "כשר"]) ∧
    (fitAfterReview false none = false ∧ fitAfterReview true none = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 8).take 7 = ["אבוה", "דר'", "זירא", "עבד", "גביותא", "תליסר", "שנין"] ∧
     (words.drop 21).take 5 = ["כי", "הוה", "חזי", "רבנן", "א\"ל"] ∧
     (words.drop 33).take 5 = ["כי", "הוה", "חזי", "אינשי", "דמתא"]) ∧
    (fitAfterReview true (some v) = fitAfterReview false (some v)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.PresumptionsForShepherdAndCollector
