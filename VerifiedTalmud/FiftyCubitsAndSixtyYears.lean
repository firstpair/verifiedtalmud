import VerifiedTalmud.Catalog
/-! 20b:5–6. Distances are in cubits from the town. The Gemara answers that one charged with the testimony remembers it even longer. The flag marks such a witness. -/
namespace Talmud.FiftyCubitsAndSixtyYears
open Catalog

def paragraph5 : List String := ["אמר", "רבי", "חנינא", "מתוך", "שהנשים", "קוברות", "שם", "נפליהן", "ומוכי", "שחין", "זרועותיהם", "עד", "חמשים", "אמה", "אזלא", "איהי", "לחודה", "טפי", "דברא", "איניש", "בהדה", "ולבית", "הקברות", "אזלא", "הלכך", "טומאה", "בארץ", "ישראל", "לא", "מחזקינן"]
def paragraph6 : List String := ["אמר", "רב", "חסדא", "ש\"מ", "מרבי", "מאיר", "האי", "סהדותא", "עד", "שיתין", "שנין", "מידכר", "טפי", "לא", "מידכר", "ולא", "היא", "התם", "הוא", "דלא", "רמיא", "עליה", "אבל", "הכא", "כיון", "דרמי", "עליה", "אפילו", "טובא", "נמי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev goesAlone (distance : Nat) : Bool := decide (distance ≤ 50)
abbrev remembers (years : Nat) (charged : Bool) : Bool := charged || decide (years ≤ 60)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 2 = ["רבי", "חנינא"]) else
  if p = «rav-chisda» then decide ((words.drop 31).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-meir» then decide ((words.drop 34).take 2 = ["מרבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 6 = ["עד", "חמשים", "אמה", "אזלא", "איהי", "לחודה"]) ∧
    (goesAlone 50 = true ∧ goesAlone 51 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 38).take 7 = ["עד", "שיתין", "שנין", "מידכר", "טפי", "לא", "מידכר"]) ∧
    (remembers 60 false = true ∧ remembers 61 false = false ∧ remembers 61 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiftyCubitsAndSixtyYears
