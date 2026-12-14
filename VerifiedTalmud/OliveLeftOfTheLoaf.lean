import VerifiedTalmud.Catalog
/-! 27b:18–19. Rava: as long as an olive-bulk remains uneaten. Rav Aḥa son of Rava puts the dilemma to Rav Ashi. The first flag marks the formula “I will not eat,” violated with the first olive-bulk. -/
namespace Talmud.OliveLeftOfTheLoaf
open Catalog

def paragraph18 : List String := ["אמר", "רבא", "נשבע", "על", "ככר", "ואכלה", "אם", "שייר", "ממנה", "כזית", "נשאל", "עליה", "אכלה", "כולה", "אין", "נשאל", "עליה"]
def paragraph19 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "ה\"ד", "אי", "דאמר", "שלא", "אוכל", "מכזית", "קמא", "עבדיה", "לאיסוריה", "אי", "דאמר", "שלא", "אוכלנה", "מאי", "איריא", "כזית"]

def words : List String := paragraph18 ++ paragraph19
abbrev mayAnnul (ateAll : Bool) := !ateAll
abbrev violated (notEatAny ateWholeLoaf : Bool) := notEatAny || ateWholeLoaf

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 19).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 22).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 6 = ["אם", "שייר", "ממנה", "כזית", "נשאל", "עליה"]) ∧
    (mayAnnul a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 4 = ["מכזית", "קמא", "עבדיה", "לאיסוריה"]) ∧
    (violated f false = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OliveLeftOfTheLoaf
