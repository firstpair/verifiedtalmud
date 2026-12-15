import VerifiedTalmud.Catalog
/-! 29a:1–3. The inputs are the rule that half counts as most, the part cut and the whole. If half counts as most, a windpipe cut halfway is already treated as mostly cut. Half damaged plus any added amount, here eleven twentieths, is a majority on either view of half. -/
namespace Talmud.HalfWindpipeAndMore
open Catalog

def paragraph1 : List String := ["כדי", "שחיטה", "אחרת", "וגמרה", "שחיטתו", "כשרה", "ואי", "אמרת", "מחצה", "על", "מחצה", "כרוב", "איטרפא", "לה"]
def paragraph2 : List String := ["מי", "סברת", "בבהמה", "לא", "בעוף", "ממה", "נפשך", "אי", "מחצה", "על", "מחצה", "כרוב", "הא", "עביד", "ליה", "רובא", "אי", "מחצה", "על", "מחצה", "אינו", "כרוב", "לא", "עבד", "ולא", "כלום"]
def paragraph3 : List String := ["ת\"ש", "הרי", "שהיה", "חצי", "קנה", "פגום", "והוסיף", "עליו", "כל", "שהוא", "וגמרו", "שחיטתו", "כשרה", "ואי", "אמרת", "מחצה", "על", "מחצה", "כרוב", "טרפה", "הויא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mostCut (halfRule : Bool) (cut total : Nat) : Bool := decide (total < 2 * cut) || (halfRule && decide (total = 2 * cut))

theorem textualCase  :
    ((words.drop 6).take 8 = ["ואי", "אמרת", "מחצה", "על", "מחצה", "כרוב", "איטרפא", "לה"]) ∧
    (mostCut true 1 2 = true ∧ mostCut false 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 41).take 9 = ["הרי", "שהיה", "חצי", "קנה", "פגום", "והוסיף", "עליו", "כל", "שהוא"]) ∧
    (mostCut h 11 20 = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HalfWindpipeAndMore
