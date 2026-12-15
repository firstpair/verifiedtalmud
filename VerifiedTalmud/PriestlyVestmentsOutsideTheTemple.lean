import VerifiedTalmud.Catalog
/-! 69a:8–9. The flags mark that he is in the Temple and that he is performing the service. In the Temple he may wear them whether or not he is serving, since they were given to be used; going out into the country in them is forbidden. The twenty-fifth: twenty and five. -/
namespace Talmud.PriestlyVestmentsOutsideTheTemple
open Catalog

def paragraph8 : List String := ["ת\"ש", "בגדי", "כהונה", "היוצא", "בהן", "למדינה", "אסור", "ובמקדש", "בין", "בשעת", "עבודה", "בין", "שלא", "בשעת", "עבודה", "מותר", "מפני", "שבגדי", "כהונה", "ניתנו", "ליהנות", "בהן", "ש\"מ"]
def paragraph9 : List String := ["ובמדינה", "לא", "והתניא", "בעשרים", "וחמשה", "[בטבת]", "יום", "הר", "גרזים", "[הוא]", "דלא", "למספד"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayWearVestments (inTemple duringService : Bool) : Bool := inTemple || (inTemple && duringService)
abbrev dayOfMonth (tens units : Nat) : Nat := tens + units

theorem textualCase (t s : Bool) :
    ((words.drop 3).take 4 = ["היוצא", "בהן", "למדינה", "אסור"]) ∧
    (mayWearVestments t s = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (t u : Nat) :
    ((words.drop 26).take 2 = ["בעשרים", "וחמשה"]) ∧
    (t = 20 → u = 5 → dayOfMonth t u = 25) := by
  refine ⟨by decide, ?_⟩
  unfold dayOfMonth
  omega

end Talmud.PriestlyVestmentsOutsideTheTemple
