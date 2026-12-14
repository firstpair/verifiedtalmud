import VerifiedTalmud.Catalog
/-! 51a:11–12. The flags record that the thieves threw the rams back and that they did so out of fear. The flag marks a stick that ends at the middle of the back. Knots in the stick are a further case not modeled. -/
namespace Talmud.StolenRamsAndBlows
open Catalog

def paragraph11 : List String := ["אמר", "רב", "מנשי", "הני", "דכרי", "דגנבי", "גנבי", "אין", "חוששין", "משום", "ריסוק", "אברים", "מאי", "טעמא", "כי", "שדו", "להו", "אמתנייהו", "שדו", "להו", "כי", "היכי", "דלירהטי", "קמייהו", "אהדרינהו", "ודאי", "חיישינן", "והני", "מילי", "דאהדרינהו", "מחמת", "יראה", "אבל", "מחמת", "תשובה", "תשובה", "מעלייתא", "הוא", "דעבדי"]
def paragraph12 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "הכה", "על", "ראשה", "והלכה", "לה", "כלפי", "זנבה", "על", "זנבה", "והלכה", "לה", "כלפי", "ראשה", "כנגד", "כל", "השדרה", "כולה", "אין", "חוששין", "משום", "ריסוקי", "אברים", "ואי", "שלים", "חוטרא", "אפלגי", "דגבא", "חיישינן", "ואי", "אית", "בה", "קיטרי", "חיישינן", "ואי", "מחיי", "אפסקיה", "חיישינן"]

def words : List String := paragraph11 ++ paragraph12
abbrev concern (returned fear : Bool) := returned && fear
abbrev worry (endsMidBack : Bool) := endsMidBack

def inPassage (p : Person) : Bool :=
  if p = «rav-menashe» then decide ((words.drop 2).take 1 = ["מנשי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 41).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 41).take 4 = ["יהודה", "אמר", "רב", "הכה"]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «rav-menashe» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 9 = ["הני", "דכרי", "דגנבי", "גנבי", "אין", "חוששין", "משום", "ריסוק", "אברים"] ∧
     (words.drop 27).take 8 = ["והני", "מילי", "דאהדרינהו", "מחמת", "יראה", "אבל", "מחמת", "תשובה"]) ∧
    (concern r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-menashe» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 57).take 6 = ["כנגד", "כל", "השדרה", "כולה", "אין", "חוששין"] ∧
     (words.drop 66).take 6 = ["ואי", "שלים", "חוטרא", "אפלגי", "דגבא", "חיישינן"]) ∧
    (worry e = false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.StolenRamsAndBlows
