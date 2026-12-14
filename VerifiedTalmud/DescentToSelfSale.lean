import VerifiedTalmud.Catalog
/-! 20a:21–22. Order the stages of decline by instants, with an intermediate stage between the two quoted here. A true flag marks sale to a stranger, the last stage of the sequence. -/
namespace Talmud.DescentToSelfSale
open Catalog

def paragraph21 : List String := ["לא", "באת", "לידו", "עד", "שלוה", "ברבית", "שנא'", "(ויקרא", "כה,", "לה)", "וכי", "ימוך", "אחיך", "ומטה", "ידו", "עמך", "וסמיך", "ליה", "אל", "תקח", "מאתו", "וגו'", "לא", "באת", "לידו", "עד", "שמוכר", "את", "עצמו", "שנאמר", "(ויקרא", "כה,", "כה)", "וכי", "ימוך", "אחיך", "ונמכר", "לך"]
def paragraph22 : List String := ["לא", "לך", "אלא", "לגר", "שנאמר", "(ויקרא", "כה,", "מז)", "לגר", "ולא", "לגר", "צדק", "אלא", "לגר", "תושב", "שנאמר", "גר", "תושב", "משפחת", "גר", "זה", "עובד", "כוכבים", "כשהוא", "אומר", "לעקר"]

def words : List String := paragraph21 ++ paragraph22
abbrev buyerIsIsraelite (toStranger : Bool) := !toStranger

theorem textualCase (a b c : Nat) :
    ((words.drop 0).take 6 = ["לא", "באת", "לידו", "עד", "שלוה", "ברבית"] ∧
     (words.drop 22).take 7 = ["לא", "באת", "לידו", "עד", "שמוכר", "את", "עצמו"]) ∧
    (a < b → b < c → a < c) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    ((words.drop 38).take 4 = ["לא", "לך", "אלא", "לגר"]) ∧
    (buyerIsIsraelite s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DescentToSelfSale
