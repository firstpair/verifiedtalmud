import VerifiedTalmud.Catalog
/-! 30a:26–27. The flag says the obstruction was permitted. The first tanna has them pay; Rabbi Yehuda exempts where it was permitted. The flag says it is the season for taking out manure. Rav Naḥman sets the mishna outside that season and attributes it to Rabbi Yehuda. -/
namespace Talmud.NotInTheSeasonOfTakingOutManure
open Catalog

def paragraph26 : List String := ["ת\"ש", "כל", "אלו", "שאמרו", "מותרין", "לקלקל", "ברשות", "הרבים", "אם", "הזיקו", "חייבין", "לשלם", "ורבי", "יהודה", "פוטר"]
def paragraph27 : List String := ["אמר", "רב", "נחמן", "מתני'", "שלא", "בשעת", "הוצאת", "זבלים", "ור'", "יהודה", "היא"]

def words : List String := paragraph26 ++ paragraph27
abbrev liable (p : Person) (permitted : Bool) : Bool := if p = «rabbi-yehudah-b-ilai» then !permitted else true
abbrev mishnaSetting (p : Person) (manureSeason : Bool) : Bool := decide (p = «rav-nachman-b-yaakov») && !manureSeason

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["ורבי", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 16).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 3 = ["ורבי", "יהודה", "פוטר"]) ∧
    (liable «rabbi-yehudah-b-ilai» b = !b ∧ liable «rav-nachman-b-yaakov» b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 19).take 4 = ["שלא", "בשעת", "הוצאת", "זבלים"]) ∧
    (mishnaSetting «rav-nachman-b-yaakov» b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NotInTheSeasonOfTakingOutManure
