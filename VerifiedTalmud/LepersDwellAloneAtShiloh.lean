import VerifiedTalmud.Catalog
/-! 117a:3–4. The flags mark a leper and another impure person in the same place. “He shall dwell alone” means no other impure person may dwell with a leper, so zavim and lepers cannot share one place; others may. The flags mark that lepers must be kept apart from zavim and that those impure from a corpse must be kept apart from the Divine Presence; with both, three camps are needed, which is the conclusion that all three were present. -/
namespace Talmud.LepersDwellAloneAtShiloh
open Catalog

def paragraph3 : List String := ["א\"ל", "רבא", "אלא", "מאי", "מחנה", "ישראל", "לא", "הואי", "נמצאו", "זבין", "ומצורעין", "משתלחין", "למקום", "אחד", "והתורה", "אמרה", "(ויקרא", "יג,", "מו)", "בדד", "ישב", "שלא", "ישב", "טמא", "אחר", "עמו"]
def paragraph4 : List String := ["אלא", "לעולם", "כולהו", "תלתא", "הוו", "ומאי", "לא", "היו", "אלא", "שתי", "מחנות", "לקליטה", "מכלל", "דבמדבר", "הואי", "קלטה", "מחנה", "לויה"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayShareCamp (leper otherImpure : Bool) : Bool := !(leper && otherImpure)
abbrev campsNeeded (leperApart corpseImpureApart : Bool) : Nat := 1 + (if leperApart then 1 else 0) + (if corpseImpureApart then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["א\"ל", "רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["שלא", "ישב", "טמא", "אחר", "עמו"]) ∧
    (mayShareCamp true true = false ∧ mayShareCamp false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 26).take 5 = ["אלא", "לעולם", "כולהו", "תלתא", "הוו"]) ∧
    (campsNeeded true true = 3 ∧ campsNeeded false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LepersDwellAloneAtShiloh
