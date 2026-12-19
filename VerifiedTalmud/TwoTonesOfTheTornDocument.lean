import VerifiedTalmud.Catalog
/-! 66a:9. In the first account he credits Rav Yehuda as a senior judge with a reason for tearing the document. In the second he discounts others in monetary law. Compare the weight of seniority alone. The next passage records Rav Naḥman’s retraction about acquisition of the field. A change of ruling remains compatible with either characterization of the earlier reply. -/
namespace Talmud.TwoTonesOfTheTornDocument
open Catalog

def words : List String := ["איכא", "דאמרי", "אמר", "ליה", "דרדקא", "קרעיה", "דכולי", "עלמא", "לגבי", "דידי", "בדינא", "דרדקי", "נינהו"]

def context66ap8 : List String := ["עבד", "רב", "נחמן", "עובדא", "גבי", "ריש", "גלותא", "כשמעתיה", "קרעיה", "רב", "יהודה", "לשטריה", "אמר", "ליה", "ריש", "גלותא", "רב", "יהודה", "קרע", "לשטרך", "אמר", "ליה", "דרדקא", "קרעיה", "גברא", "רבה", "קרעיה", "חזא", "ביה", "טעמא", "וקרעיה"]
def context66ap10 : List String := ["הדר", "אמר", "רב", "נחמן", "אפילו", "בשעת", "מתן", "מעות", "לא", "קנה", "ולא", "כלום", "איתיביה", "רבא", "לרב", "נחמן", "אם", "אי", "אתה", "נותן", "לי", "מכאן", "ועד", "שלש", "שנים", "הרי", "היא", "שלי", "הרי", "היא", "שלו"]
def respects (dismissive senior : Bool) := !dismissive && senior
def accepts (initial retracted : Bool) := initial && !retracted
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context66ap8.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context66ap8.drop 9).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (senior : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 6 = ["איכא", "דאמרי", "אמר", "ליה", "דרדקא", "קרעיה"] ∧
     (words.drop 6).take 7 = ["דכולי", "עלמא", "לגבי", "דידי", "בדינא", "דרדקי", "נינהו"]) ∧
    (((context66ap8.drop 24).take 7 = ["גברא", "רבה", "קרעיה", "חזא", "ביה", "טעמא", "וקרעיה"]) ∧ (respects false senior ≠ respects true senior ↔ senior = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases senior <;> decide

theorem consequence (tone : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 2 = ["איכא", "דאמרי"] ∧
     (words.drop 6).take 7 = ["דכולי", "עלמא", "לגבי", "דידי", "בדינא", "דרדקי", "נינהו"]) ∧
    (((context66ap10.drop 0).take 12 = ["הדר", "אמר", "רב", "נחמן", "אפילו", "בשעת", "מתן", "מעות", "לא", "קנה", "ולא", "כלום"]) ∧ (accepts true true = false ∧ (respects tone true = false ↔ tone = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases tone <;> decide

end Talmud.TwoTonesOfTheTornDocument
