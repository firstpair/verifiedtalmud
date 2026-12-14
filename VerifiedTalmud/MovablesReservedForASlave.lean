import VerifiedTalmud.Catalog
/-! 150a:9. The first flag records that the giver kept back movable property. A marriage contract is treated as land. A slave is treated as movable property, so a movable kept back is a reservation of like kind. -/
namespace Talmud.MovablesReservedForASlave
open Catalog

def words : List String := ["ואמר", "רב", "דימי", "בר", "יוסף", "אמר", "רבי", "אלעזר", "עשו", "מטלטלין", "שיור", "אצל", "עבד", "ולא", "עשו", "מטלטלין", "שיור", "אצל", "כתובה", "ואמר", "ליה", "רבא", "לרב", "נחמן", "מאי", "טעמא", "עבדא", "מטלטלא", "הוא", "ומטלטלא", "למטלטלא", "הוי", "שיור", "וכתובת", "אשה", "מקרקעא", "הוא", "ומטלטלא", "למקרקעא", "לא", "הוי", "שיור"]

abbrev reservation (movableKept subjectIsLand : Bool) := movableKept && !subjectIsLand

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-b-yosef» then decide ((words.drop 1).take 4 = ["רב", "דימי", "בר", "יוסף"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["רבי", "אלעזר"]) else
  if p = «rava» then decide ((words.drop 20).take 2 = ["ליה", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 22).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-dimi-b-yosef» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 37).take 5 = ["ומטלטלא", "למקרקעא", "לא", "הוי", "שיור"]) ∧
    (reservation m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-dimi-b-yosef» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 5 = ["עשו", "מטלטלין", "שיור", "אצל", "עבד"]) ∧
    (reservation true false = true ∧ reservation true true = false ∧ reservation false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MovablesReservedForASlave
