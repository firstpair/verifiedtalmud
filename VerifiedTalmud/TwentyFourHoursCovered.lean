import VerifiedTalmud.Catalog
/-! 20b:7–8. Twenty-four hours: for Babylonia six of the old moon and eighteen of the new, for the Land of Israel six of the new and eighteen of the old. Rav Ashi: it refutes witnesses who claim to have seen the old and the new moon less than twenty-four hours apart. -/
namespace Talmud.TwentyFourHoursCovered
open Catalog

def paragraph7 : List String := ["אמר", "רבי", "זירא", "אמר", "רב", "נחמן", "כ\"ד", "שעי", "מכסי", "סיהרא", "לדידן", "שית", "מעתיקא", "ותמני", "סרי", "מחדתא", "לדידהו", "שית", "מחדתא", "ותמני", "סרי", "מעתיקא"]
def paragraph8 : List String := ["למאי", "נפקא", "מינה", "אמר", "רב", "אשי", "לאכחושי", "סהדי"]

def words : List String := paragraph7 ++ paragraph8
abbrev covered (oldHours newHours : Nat) : Nat := oldHours + newHours
abbrev refuted (hoursBetweenSightings : Nat) : Bool := decide (hoursBetweenSightings < 24)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "זירא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-ashi» then decide ((words.drop 25).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 6 = ["לדידן", "שית", "מעתיקא", "ותמני", "סרי", "מחדתא"]) ∧
    (covered 6 18 = 24 ∧ covered 18 6 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 22).take 8 = ["למאי", "נפקא", "מינה", "אמר", "רב", "אשי", "לאכחושי", "סהדי"]) ∧
    (refuted 20 = true ∧ refuted 24 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwentyFourHoursCovered
