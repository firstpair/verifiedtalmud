import VerifiedTalmud.Catalog
/-! 34b:1–2. The first flag marks a borrower who denies the loan entirely, the second that witnesses saw the money taken. The question is whether such witnesses change the outcome; they do for one who denies everything. The flags are as above. If he says the matter never happened, the witnesses establish him as a denier; if he says he took the money but it was his own, the witnesses add nothing. The question therefore has no case left; the speaker, Rav Hamnuna, is left unnamed because the catalog has two entries for him. -/
namespace Talmud.CountingInFrontOfWitnesses
open Catalog

def paragraph1 : List String := ["ועדים", "רואין", "אותו", "מבחוץ", "מאי"]
def paragraph2 : List String := ["א\"ל", "רב", "המנונא", "והלה", "מה", "טוען", "אי", "אמר", "לא", "היו", "דברים", "מעולם", "הוחזק", "כפרן", "אי", "אמר", "אין", "שקלי", "ודידי", "שקלי", "כי", "אתו", "עדים", "מאי", "הוי", "א\"ל", "המנונא", "את", "עול", "תא"]

def words : List String := paragraph1 ++ paragraph2
abbrev denier (deniesLoan seenTaking : Bool) := deniesLoan && seenTaking

theorem textualCase (x : Bool) :
    ((words.drop 0).take 5 = ["ועדים", "רואין", "אותו", "מבחוץ", "מאי"]) ∧
    (denier true true = true ∧ denier true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (d s : Bool) :
    ((words.drop 19).take 11 = ["אי", "אמר", "אין", "שקלי", "ודידי", "שקלי", "כי", "אתו", "עדים", "מאי", "הוי"]) ∧
    (denier false s = false ∧ (denier d true = true → d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.CountingInFrontOfWitnesses
