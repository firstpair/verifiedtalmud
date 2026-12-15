import VerifiedTalmud.Catalog
/-! 82a:13–14. Limit the model to inward movement of the blood and outward movement of the offering. Both replies are negative. Treat each ground as independently sufficient within this inference. -/
namespace Talmud.MosesAsksAaronAboutTwoBoundaries
open Catalog

def paragraph13 : List String := ["דכתיב", "(ויקרא", "י,", "יח)", "הן", "לא", "הובא", "את", "דמה", "אל", "הקדש", "פנימה", "אמר", "לו", "משה", "לאהרן", "מדוע", "לא", "אכלתם", "את", "החטאת", "שמא", "נכנס", "דמה", "לפני", "ולפנים", "אמר", "לו", "לאו"]
def paragraph14 : List String := ["אמר", "לו", "שמא", "חוץ", "למחיצתה", "יצתה", "אמר", "לו", "לאו", "בקודש", "היתה", "אמר", "לו", "אי", "בקודש", "היתה", "והן", "לא", "הובא", "את", "דמה", "אל", "הקדש", "פנימה", "מדוע", "לא", "אכלתם", "אותה", "מכלל", "דאי", "נפקא", "אי", "נמי", "עייל", "דמה", "לפנים", "בת", "שריפה", "היא"]

def words : List String := paragraph13 ++ paragraph14
abbrev grounds (bloodInside meatOutside : Bool) := bloodInside || meatOutside

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 14).take 1 = ["משה"]) else
  if p = «aaron» then decide ((words.drop 15).take 1 = ["לאהרן"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 12).take 4 = ["אמר", "לו", "משה", "לאהרן"] ∧
     (words.drop 21).take 8 = ["שמא", "נכנס", "דמה", "לפני", "ולפנים", "אמר", "לו", "לאו"] ∧
     (words.drop 31).take 7 = ["שמא", "חוץ", "למחיצתה", "יצתה", "אמר", "לו", "לאו"]) ∧
    (grounds false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 57).take 11 = ["מכלל", "דאי", "נפקא", "אי", "נמי", "עייל", "דמה", "לפנים", "בת", "שריפה", "היא"]) ∧
    (grounds b true = true ∧ grounds true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MosesAsksAaronAboutTwoBoundaries
