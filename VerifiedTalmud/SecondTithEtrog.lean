import VerifiedTalmud.Catalog
/-! 35b:10–11. The flags give the two reasons; either suffices, and here both hold. The Rabbis, by whom money law does not apply. -/
namespace Talmud.SecondTithEtrog
open Catalog

def paragraph10 : List String := ["של", "מעשר", "שני", "שבירושלים:", "למ\"ד", "מפני", "שמכשירה", "הרי", "מכשירה", "למ\"ד", "מפני", "שמפסידה", "הרי", "מפסידה:"]
def paragraph11 : List String := ["ואם", "נטל", "כשרה:", "למ\"ד", "מפני", "שאין", "בה", "היתר", "אכילה", "דברי", "הכל", "למ\"ד", "לפי", "שאין", "בה", "דין", "ממון", "הא", "מני", "רבנן", "היא:"]

def words : List String := paragraph10 ++ paragraph11
abbrev unfit2289 (susceptible loses : Bool) := susceptible || loses

theorem textualCase (s l : Bool) :
    ((words.drop 4).take 10 = ["למ\"ד", "מפני", "שמכשירה", "הרי", "מכשירה", "למ\"ד", "מפני", "שמפסידה", "הרי", "מפסידה:"]) ∧
    (unfit2289 true true = true ∧ unfit2289 s l = (s || l)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence  :
    ((words.drop 31).take 4 = ["הא", "מני", "רבנן", "היא:"]) ∧
    (unfit2289 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondTithEtrog
