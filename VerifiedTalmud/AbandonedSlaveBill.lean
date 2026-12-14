import VerifiedTalmud.Catalog
/-! 39a:12. The flags record renunciation of ownership and a bill of manumission. This follows the statement Ulla reports from Rabbi Yoḥanan. Both steps are needed. The intermediate status of a renounced slave without a bill is not described further. -/
namespace Talmud.AbandonedSlaveBill
open Catalog

def words : List String := ["כי", "סליק", "ר'", "חייא", "בר", "יוסף", "אמר", "להאי", "שמעתא", "דרב", "קמיה", "דר'", "יוחנן", "א\"ל", "אמר", "רב", "הכי", "והוא", "לא", "אמר", "הכי", "והאמר", "עולא", "אמר", "ר'", "יוחנן", "המפקיר", "עבדו", "יצא", "לחירות", "וצריך", "גט", "שחרור"]

abbrev fullyFree (abandoned bill : Bool) := abandoned && bill

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 3).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «ulla» then decide ((words.drop 22).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 7 = ["המפקיר", "עבדו", "יצא", "לחירות", "וצריך", "גט", "שחרור"]) ∧
    (fullyFree true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 3 = ["וצריך", "גט", "שחרור"]) ∧
    (fullyFree a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AbandonedSlaveBill
