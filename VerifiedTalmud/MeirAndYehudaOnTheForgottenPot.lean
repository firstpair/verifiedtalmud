import VerifiedTalmud.Catalog
/-! 38a:3–4. Food not fully cooked may be eaten only if left unwittingly; fully heated water and fully cooked food may be eaten either way. The first flag is an unwitting act; the second food fully cooked before Shabbat. Fully heated water is permitted because shrinking harms it; fully cooked food is forbidden because shrinking improves it. The first flag is full cooking; the second that shrinking harms the food. -/
namespace Talmud.MeirAndYehudaOnTheForgottenPot
open Catalog

def paragraph3 : List String := ["מיתיבי", "שכח", "קדירה", "על", "גבי", "כירה", "ובישלה", "בשבת", "בשוגג", "יאכל", "במזיד", "לא", "יאכל", "בד\"א", "בחמין", "שלא", "הוחמו", "כל", "צורכן", "ותבשיל", "שלא", "בישל", "כל", "צורכו", "אבל", "חמין", "שהוחמו", "כל", "צורכן", "ותבשיל", "שבישל", "כל", "צורכו", "בין", "בשוגג", "בין", "במזיד", "יאכל", "דברי", "ר\"מ"]
def paragraph4 : List String := ["ר'", "יהודה", "אומר", "חמין", "שהוחמו", "כל", "צורכן", "מותרין", "מפני", "שמצטמק", "ורע", "לו", "ותבשיל", "שבישל", "כל", "צורכו", "אסור", "מפני", "שמצטמק", "ויפה", "לו", "וכל", "המצטמק", "ויפה", "לו", "כגון", "כרוב", "ופולים", "ובשר", "טרוף", "אסור", "וכל", "המצטמק", "ורע", "לו", "מותר"]

def words : List String := paragraph3 ++ paragraph4
abbrev meirPermits (unwitting fullyCooked : Bool) := unwitting || fullyCooked
abbrev yehudaPermits (fullyCooked shrinkingHarms : Bool) := fullyCooked && shrinkingHarms

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 38).take 2 = ["דברי", "ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 40).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 16 = ["אבל", "חמין", "שהוחמו", "כל", "צורכן", "ותבשיל", "שבישל", "כל", "צורכו", "בין", "בשוגג", "בין", "במזיד", "יאכל", "דברי", "ר\"מ"]) ∧
    (meirPermits u true = true ∧ meirPermits false false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 43).take 18 = ["חמין", "שהוחמו", "כל", "צורכן", "מותרין", "מפני", "שמצטמק", "ורע", "לו", "ותבשיל", "שבישל", "כל", "צורכו", "אסור", "מפני", "שמצטמק", "ויפה", "לו"]) ∧
    (yehudaPermits true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MeirAndYehudaOnTheForgottenPot
