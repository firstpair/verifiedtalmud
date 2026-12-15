import VerifiedTalmud.Catalog
/-! 6b:12–14. Rabbi Natan says kindling was singled out to divide, so it remains a full labor; Rabbi Yosei says it was singled out as a mere prohibition. The flag says the court’s act is cooking a wick. Rabbi Yosei’s mere prohibition concerns bare kindling; the court’s execution by burning is cooking a lead wick, a different labor. -/
namespace Talmud.KindlingSingledOutAndTheWick
open Catalog

def paragraph12 : List String := ["מאי", "לאו", "רבי", "נתן", "היא", "דאמר", "לחלק", "יצתה", "וטעמא", "דכתב", "רחמנא", "לא", "תבערו", "הא", "לאו", "הכי", "דחי"]
def paragraph13 : List String := ["לא", "רבי", "יוסי", "ותיהוי", "נמי", "ר'", "יוסי", "אימר", "דאמר", "רבי", "יוסי", "הבערה", "ללאו", "יצתה", "הבערה", "גרידתא"]
def paragraph14 : List String := ["הבערה", "דב\"ד", "בישול", "פתילה", "הוא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev fullLabor (sage : Person) : Bool := decide (sage = «rabbi-natan-habavli»)
abbrev coveredByLav (sage : Person) (courtActIsCooking : Bool) : Bool := decide (sage = «rabbi-yose-b-chalafta») && !courtActIsCooking

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 2).take 2 = ["רבי", "נתן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 6 = ["רבי", "נתן", "היא", "דאמר", "לחלק", "יצתה"]) ∧
    (fullLabor «rabbi-natan-habavli» = true ∧ fullLabor «rabbi-yose-b-chalafta» = false ∧ coveredByLav «rabbi-natan-habavli» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 35).take 3 = ["בישול", "פתילה", "הוא"]) ∧
    (coveredByLav «rabbi-yose-b-chalafta» true = false ∧ coveredByLav «rabbi-yose-b-chalafta» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KindlingSingledOutAndTheWick
