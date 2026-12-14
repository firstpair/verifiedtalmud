import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6b:5–7. She committed adultery in the Temple courtyard after the offering was sanctified, so it was sanctified properly and is burned. The flags mark sanctification before the sin and the coming of witnesses. She needed to relieve herself and was left alone; the function marks the sota as unguarded in Rav Ashi’s case only when she went aside to relieve herself. -/
namespace Talmud.AdulteryInTheTempleCourtyard
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יהודה", "מדיסקרתא", "כגון", "שזינתה", "בעזרה", "דכי", "קדוש", "מעיקרא", "שפיר", "קדוש"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "משרשיא", "והלא", "פירחי", "כהונה", "מלוין", "אותה", "שזינתה", "מפירחי", "כהונה", "עצמן"]
def paragraph7 : List String := ["רב", "אשי", "אמר", "כגון", "שנצרכה", "לנקביה", "דאטו", "פירחי", "כהונה", "בכיפה", "תלי", "לה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev offeringBurned (sanctifiedBeforeSin witnesses : Bool) : Bool := sanctifiedBeforeSin && witnesses
abbrev unguarded (sage : Person) (relieving : Bool) : Bool := if sage = «rav-ashi» then relieving else true

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-of-diskarta» then decide ((words.drop 1).take 3 = ["רב", "יהודה", "מדיסקרתא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 14).take 2 = ["רב", "משרשיא"]) else
  if p = «rav-ashi» then decide ((words.drop 25).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 3 = ["כגון", "שזינתה", "בעזרה"]) ∧
    (offeringBurned s w = true ↔ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 28).take 3 = ["כגון", "שנצרכה", "לנקביה"]) ∧
    (unguarded «rav-ashi» true = true ∧ unguarded «rav-ashi» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdulteryInTheTempleCourtyard
