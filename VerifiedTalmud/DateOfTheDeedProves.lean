import VerifiedTalmud.Catalog
/-! 136a:8–9. A true flag marks the question of the ruling. The reason is the other question, which Rav Naḥman undertakes to answer himself. A true flag records that the date of the deed is itself proof of when the gift takes effect. -/
namespace Talmud.DateOfTheDeedProves
open Catalog

def paragraph8 : List String := ["רבי", "יוסי", "אומר", "אינו", "צריך:", "רבה", "בר", "אבוה", "חלש", "על", "לגביה", "רב", "הונא", "ורב", "נחמן", "אמר", "ליה", "רב", "הונא", "לרב", "נחמן", "בעי", "מיניה", "הלכה", "כרבי", "יוסי", "או", "אין", "הלכה", "כר'", "יוסי", "אמר", "ליה", "טעמיה", "דרבי", "יוסי", "לא", "ידענא", "הלכה", "איבעי", "מיניה", "אמר", "ליה", "את", "בעי", "מיניה", "אי", "הלכה", "אי", "לא", "וטעמיה", "אנא", "אמינא", "לך"]
def paragraph9 : List String := ["בעא", "מיניה", "אמר", "ליה", "הכי", "אמר", "רב", "הלכה", "כרבי", "יוסי", "בתר", "דנפקו", "אמר", "ליה", "היינו", "טעמיה", "דרבי", "יוסי", "דאמר", "זמנו", "של", "שטר", "מוכיח", "עליו", "תניא", "נמי", "הכי", "רבי", "יוסי", "אומר", "אינו", "צריך", "מפני", "שזמנו", "של", "שטר", "מוכיח", "עליו"]

def words : List String := paragraph8 ++ paragraph9
abbrev askTheSick (aboutRuling : Bool) := aboutRuling
abbrev clauseNeeded (dateProves : Bool) := !dateProves

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 5).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav-huna» then decide ((words.drop 11).take 3 = ["רב", "הונא", "ורב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 2 = ["ורב", "נחמן"]) else
  if p = «rav» then decide ((words.drop 59).take 3 = ["אמר", "רב", "הלכה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 8 = ["טעמיה", "דרבי", "יוסי", "לא", "ידענא", "הלכה", "איבעי", "מיניה"]) ∧
    (askTheSick r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     (words.drop 73).take 5 = ["זמנו", "של", "שטר", "מוכיח", "עליו"]) ∧
    (clauseNeeded d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DateOfTheDeedProves
