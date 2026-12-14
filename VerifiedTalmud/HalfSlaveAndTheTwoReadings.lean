import VerifiedTalmud.Catalog
/-! 41b:18. One half is enslaved and one is free. Rabba sets it in a release by money. For Rav Yosef the Gemara asks whether it follows Rabbi alone. Ravina’s answer is cut off and he is not linked. -/
namespace Talmud.HalfSlaveAndTheTwoReadings
open Catalog

def words : List String := ["אלא", "מתניתין", "דקתני", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "בשלמא", "לרבה", "מוקים", "לה", "בכסף", "ודברי", "הכל", "אלא", "לרב", "יוסף", "לימא", "רבי", "היא", "ולא", "רבנן", "אמר", "רבינא"]

abbrev agreedByAll (rabbaReading : Bool) := rabbaReading

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 1 = ["לרבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (slaveHalf freeHalf : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 6 = ["מי", "שחציו", "עבד", "וחציו", "בן", "חורין"]) ∧
    (slaveHalf = 1 → freeHalf = 1 → slaveHalf + freeHalf = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 7 = ["בשלמא", "לרבה", "מוקים", "לה", "בכסף", "ודברי", "הכל"]) ∧
    (agreedByAll r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HalfSlaveAndTheTwoReadings
