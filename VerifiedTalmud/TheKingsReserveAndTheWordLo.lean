import VerifiedTalmud.Catalog
/-! 21b:10–12. Compare basic provision with liberal provision for the troops. Both readings exclude personal accumulation. Compare a universal limit with the royal limit on wives. Other restrictions remain outside the model. -/
namespace Talmud.TheKingsReserveAndTheWordLo
open Catalog

def paragraph10 : List String := ["וכסף", "וזהב", "לא", "ירבה", "לו", "אלא", "כדי", "ליתן", "אספניא:", "ת\"ר", "(דברים", "יז,", "יז)", "וכסף", "וזהב", "לא", "ירבה", "לו", "יכול", "אפילו", "כדי", "ליתן", "אספניא", "ת\"ל", "לו", "לו", "אינו", "מרבה", "אבל", "מרבה", "הוא", "כדי", "ליתן", "אספניא"]
def paragraph11 : List String := ["טעמא", "דכתב", "רחמנא", "לו", "הא", "לאו", "הכי", "הוה", "אמינא", "אפילו", "כדי", "ליתן", "אספניא", "נמי", "לא", "לא", "צריכא", "להרווחה"]
def paragraph12 : List String := ["השתא", "דאמרת", "לו", "לדרשה", "(דברים", "יז,", "יז)", "לא", "ירבה", "לו", "נשים", "מאי", "דרשת", "ביה", "למעוטי", "הדיוטות"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev permittedFunds (personal _generous : Bool) := !personal
abbrev bareProvision (personal generous : Bool) := !personal && !generous
abbrev exceedsRoyalLimit (king over : Bool) := king && over

theorem textualCase (p g : Bool) :
    ((words.drop 25).take 9 = ["לו", "אינו", "מרבה", "אבל", "מרבה", "הוא", "כדי", "ליתן", "אספניא"] ∧
     (words.drop 49).take 3 = ["לא", "צריכא", "להרווחה"]) ∧
    (permittedFunds p g ≠ bareProvision p g ↔ p = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

theorem consequence (k over : Bool) :
    ((words.drop 59).take 9 = ["לא", "ירבה", "לו", "נשים", "מאי", "דרשת", "ביה", "למעוטי", "הדיוטות"]) ∧
    (over ≠ exceedsRoyalLimit k over ↔ k = false ∧ over = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases over <;> decide

end Talmud.TheKingsReserveAndTheWordLo
