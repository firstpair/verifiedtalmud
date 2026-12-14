import VerifiedTalmud.Catalog
/-! 108a:14. He bought for two hundred what was worth one hundred. A true flag marks land. Mar Kashisha son of Rav Ḥisda reports the ruling to Rav Ashi. -/
namespace Talmud.NoOverreachingForLand
open Catalog

def words : List String := ["זבן", "במאתן", "ושויא", "מאה", "סבור", "מינה", "מצי", "אמר", "ליה", "לתקוני", "שדרתיך", "ולא", "לעוותי", "אמר", "ליה", "מר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי", "הכי", "אמרי", "נהרדעי", "משום", "דרב", "נחמן", "אין", "אונאה", "לקרקעות"]

abbrev overreaching (land : Bool) := !land

def inPassage (p : Person) : Bool :=
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 15).take 5 = ["מר", "קשישא", "בריה", "דרב", "חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 20).take 2 = ["לרב", "אשי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 26).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (paid worth : Nat) :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["זבן", "במאתן", "ושויא", "מאה"]) ∧
    (paid = 200 → worth = 100 → paid = 2 * worth) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Bool) :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 28).take 3 = ["אין", "אונאה", "לקרקעות"]) ∧
    (overreaching l = false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.NoOverreachingForLand
