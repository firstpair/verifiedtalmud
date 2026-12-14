import VerifiedTalmud.Catalog
/-! 59a:11. Grapes are not yet wine, so the first flag is false. The proverb about the nazirite supplies a precaution. Rav Yeimar raises an objection from a teaching about grapes brought in baskets. The model shows what the objection would need. -/
namespace Talmud.GrapesToThePress
open Catalog

def words : List String := ["בעו", "מיניה", "מרב", "כהנא", "עובד", "כוכבים", "מהו", "שיוליך", "ענבים", "לגת", "אמר", "להו", "אסור", "משום", "לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב", "איתיביה", "רב", "יימר", "לרב", "כהנא", "עובד", "כוכבים", "שהביא", "ענבים", "לגת", "בסלין"]

abbrev prohibited (isWine precaution : Bool) := isWine || precaution

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar» then decide ((words.drop 25).take 1 = ["יימר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yeimar» = true ∧
     (words.drop 14).take 9 = ["לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]) ∧
    (prohibited false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w p : Bool) :
    (inPassage «rav-yeimar» = true ∧
     (words.drop 28).take 6 = ["עובד", "כוכבים", "שהביא", "ענבים", "לגת", "בסלין"]) ∧
    (prohibited w p = false ↔ w = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

end Talmud.GrapesToThePress
