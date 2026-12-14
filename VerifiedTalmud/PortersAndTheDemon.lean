import VerifiedTalmud.Catalog
/-! 105b:16–17. A true flag means the defendant departed from his usual place. Mar bar Rav Ashi rejects the defence and orders payment. The flags record goods that are tied, sealed, measured or counted. Only goods with none of these marks are available. -/
namespace Talmud.PortersAndTheDemon
open Catalog

def paragraph16 : List String := ["הנהו", "שקולאי", "דהוו", "דרו", "חביתא", "דחמרא", "בעו", "לאיתפוחי", "אותבוה", "תותי", "מרזיבא", "פקעה", "אתו", "לקמיה", "דמר", "בר", "רב", "אשי", "אפיק", "שיפורי", "שמתיה", "אתא", "לקמיה", "אמר", "ליה", "אמאי", "תעביד", "הכי", "אמר", "ליה", "היכי", "אעביד", "כי", "אותביה", "באונאי"]
def paragraph17 : List String := ["אמר", "ליה", "את", "בדוכתא", "דשכיחי", "רבים", "מאי", "בעית", "את", "הוא", "דשנית", "זיל", "שלים", "אמר", "ליה", "השתא", "נמי", "ליקבע", "לי", "מר", "זימנא", "ואפרע", "קבע", "ליה", "זימנא", "כי", "מטא", "זימנא", "איעכב", "כי", "אתא", "אמר", "ליה", "אמאי", "לא", "אתית", "בזמנך", "אמר", "ליה", "כל", "מילי", "דצייר", "וחתים", "וכייל", "ומני", "לית", "לן", "רשותא", "למשקל", "מיניה", "עד", "דמשכחינן", "מידי", "דהפקרא"]

def words : List String := paragraph16 ++ paragraph17
abbrev mustPay (deviated : Bool) := deviated
abbrev takeable (tied sealed measured counted : Bool) := !(tied || sealed || measured || counted)

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 14).take 4 = ["דמר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 18).take 3 = ["אפיק", "שיפורי", "שמתיה"] ∧
     (words.drop 43).take 5 = ["את", "הוא", "דשנית", "זיל", "שלים"]) ∧
    (mustPay d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b c d : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 74).take 11 = ["כל", "מילי", "דצייר", "וחתים", "וכייל", "ומני", "לית", "לן", "רשותא", "למשקל", "מיניה"]) ∧
    (takeable a b c d = true ↔ a = false ∧ b = false ∧ c = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.PortersAndTheDemon
