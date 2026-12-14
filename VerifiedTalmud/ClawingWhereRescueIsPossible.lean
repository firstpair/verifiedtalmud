import VerifiedTalmud.Catalog
/-! 52b:18–19. The flags record that the animal was attacked and that rescuers were present. Beribbi is left unnamed because several catalog entries carry that title. The first flag says others could rescue it, the second that it rescued itself. Saving itself counts like rescue by others. Rav Kahana, in whose house it happened, is left unnamed until the catalog separates the Sages of that name. -/
namespace Talmud.ClawingWhereRescueIsPossible
open Catalog

def paragraph18 : List String := ["איכא", "דאמרי", "הא", "מני", "בריבי", "היא", "דתניא", "בריבי", "אומר", "לא", "אמרו", "יש", "דרוסה", "אלא", "במקום", "שיש", "מצילין", "אבל", "במקום", "שאין", "מצילין", "אין", "דרוסה"]
def paragraph19 : List String := ["ובמקום", "שאין", "מצילין", "אין", "דרוסה", "והא", "ההיא", "תרנגולת", "דהואי", "בי", "רב", "כהנא", "דרהט", "חתול", "בתרה", "ועל", "לאידרונא", "ואיתחיד", "דשא", "באפיה", "ומחייה", "לדשא", "בסיחופיה", "ואישתכח", "עליה", "חמשה", "קורטי", "דמא", "הצלת", "עצמה", "נמי", "כהצלת", "אחרים", "דמיא"]

def words : List String := paragraph18 ++ paragraph19
abbrev clawed (attacked rescuersPresent : Bool) := attacked && rescuersPresent
abbrev rescueCounts (others self : Bool) := others || self

theorem textualCase (r : Bool) :
    ((words.drop 9).take 8 = ["לא", "אמרו", "יש", "דרוסה", "אלא", "במקום", "שיש", "מצילין"]) ∧
    (clawed true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    ((words.drop 51).take 6 = ["הצלת", "עצמה", "נמי", "כהצלת", "אחרים", "דמיא"]) ∧
    (rescueCounts false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ClawingWhereRescueIsPossible
