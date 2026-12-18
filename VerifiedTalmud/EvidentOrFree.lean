import VerifiedTalmud.Catalog
/-! 4a:13–14. The flags say whether the juxtaposition is evident and whether the verse is superfluous; either reason suffices. It would be unnecessary otherwise, so the second reason holds alone. -/
namespace Talmud.EvidentOrFree
open Catalog

def paragraph13 : List String := ["ובמשנה", "תורה", "מאי", "טעמא", "דדריש", "איבעית", "אימא", "משום", "דמוכח", "ואיבעית", "אימא", "משום", "דמופני"]
def paragraph14 : List String := ["איבעית", "אימא", "משום", "דמוכח", "דאם", "כן", "לכתביה", "רחמנא", "גבי", "עריות", "ואיבעית", "אימא", "משום", "דמופני", "דאם", "כן", "לכתוב", "רחמנא", "לא", "יקח", "איש", "את", "אשת", "אביו", "לא", "יגלה", "כנף", "אביו", "למה", "לי"]

def words : List String := paragraph13 ++ paragraph14
abbrev derives2259 (evident free : Bool) := evident || free

theorem textualCase (e f : Bool) :
    ((words.drop 5).take 8 = ["איבעית", "אימא", "משום", "דמוכח", "ואיבעית", "אימא", "משום", "דמופני"]) ∧
    (derives2259 e f = true ↔ e = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

theorem consequence  :
    ((words.drop 37).take 6 = ["לא", "יגלה", "כנף", "אביו", "למה", "לי"]) ∧
    (derives2259 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvidentOrFree
