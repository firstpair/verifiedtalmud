import VerifiedTalmud.Catalog
/-! 86b:3. Compare lifting with a rule also admitting pulling. Assume a valid lifting works under both views and that other conditions are met. Fix both the position and whether lifting has occurred. -/
namespace Talmud.SmallAnimalAcquisition
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ת\"ש", "בהמה", "גסה", "נקנית", "במסירה", "והדקה", "בהגבהה", "דברי", "ר\"מ", "ור\"ש", "בן", "אלעזר", "וחכ\"א", "בהמה", "דקה", "במשיכה", "והא", "בהמה", "דקה", "דבר", "הגבהה", "היא", "וקתני", "דקני", "במשיכה", "שאני", "בהמה", "דסרכא"]

abbrev effective (sages lifted pulled : Bool) := lifted || (sages && pulled)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 1 = ["אשי"]) else
  if p = «rabbi-meir» then decide ((words.drop 12).take 1 = ["ר\"מ"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 13).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (l p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 9).take 7 = ["והדקה", "בהגבהה", "דברי", "ר\"מ", "ור\"ש", "בן", "אלעזר"] ∧
     (words.drop 16).take 4 = ["וחכ\"א", "בהמה", "דקה", "במשיכה"]) ∧
    (effective true l p ≠ effective false l p ↔ l = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

theorem consequence (s l : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 20).take 9 = ["והא", "בהמה", "דקה", "דבר", "הגבהה", "היא", "וקתני", "דקני", "במשיכה"]) ∧
    (effective s l true ≠ effective s l false ↔ s = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.SmallAnimalAcquisition
