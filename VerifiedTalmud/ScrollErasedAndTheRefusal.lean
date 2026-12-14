import VerifiedTalmud.Catalog
/-! 20a:5–6. The first flag says the scroll was already erased, the second that she refuses to drink. Before erasure her refusal sequesters the scroll; after it she is forced to drink. The first flag says she is guilty, the second that she drank. A guilty woman who drinks shows the signs at once and is removed so that she not render the courtyard impure. -/
namespace Talmud.ScrollErasedAndTheRefusal
open Catalog

def paragraph5 : List String := ["מתני׳", "עד", "שלא", "נמחקה", "המגילה", "אמרה", "איני", "שותה", "מגילתה", "נגנזת", "ומנחתה", "מתפזרת", "על", "הדשן", "ואין", "מגילתה", "כשרה", "להשקות", "בה", "סוטה", "אחרת", "נמחקה", "המגילה", "ואמרה", "טמאה", "אני", "המים", "נשפכין", "ומנחתה", "מתפזרת", "על", "בית", "הדשן", "נמחקה", "המגילה", "ואמרה", "איני", "שותה", "מערערין", "אותה", "ומשקין", "אותה", "בעל", "כרחה"]
def paragraph6 : List String := ["אינה", "מספקת", "לשתות", "עד", "שפניה", "מוריקות", "ועיניה", "בולטות", "והיא", "מתמלאת", "גידין", "והם", "אומרים", "הוציאוה", "שלא", "תטמא", "העזרה"]

def words : List String := paragraph5 ++ paragraph6
abbrev forcedToDrink (erased refuses : Bool) := erased && refuses
abbrev removeHer (guilty drank : Bool) := guilty && drank

theorem textualCase (e r : Bool) :
    ((words.drop 38).take 6 = ["מערערין", "אותה", "ומשקין", "אותה", "בעל", "כרחה"]) ∧
    (forcedToDrink e r = true ↔ e = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

theorem consequence (g d : Bool) :
    ((words.drop 57).take 4 = ["הוציאוה", "שלא", "תטמא", "העזרה"]) ∧
    (removeHer g d = true ↔ g = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

end Talmud.ScrollErasedAndTheRefusal
