import VerifiedTalmud.Catalog
/-! 17b:8–9. Outcome 1 is disqualification without excision and 2 is excision. For intent to leave the blood both views give outcome 1, which is the difficulty raised. Rabbi Elazar is left unlinked. For the other intents Rabbi Yehuda’s side holds one liable to excision, and Rabbi Elazar’s side does not. -/
namespace Talmud.LeavingBloodOvernight
open Catalog

def paragraph8 : List String := ["אלא", "אליבא", "דר\"א", "ואמר", "ר'", "אלעזר", "אף", "בזו", "ר\"א", "פוסל", "וחכמים", "מכשירין", "ר'", "אלעזר", "היינו", "ר'", "יהודה"]
def paragraph9 : List String := ["אלא", "לאו", "כרת", "איכא", "בינייהו", "דר'", "יהודה", "(דת\"ק)", "סבר", "להניח", "פסולא", "בעלמא", "בהנך", "כרת", "נמי", "מיחייב", "ואתא", "ר'", "אלעזר", "למימר", "אידי", "ואידי", "פסול", "ואין", "בו", "כרת"]

def words : List String := paragraph8 ++ paragraph9
abbrev outcome (elazarView leaveIntent : Bool) : Nat := if elazarView then 1 else if leaveIntent then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 1 = ["יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 2 = ["אלעזר", "היינו"]) ∧
    (outcome true l = outcome false true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 3 = ["כרת", "איכא", "בינייהו"]) ∧
    (outcome v false = 2 ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.LeavingBloodOvernight
