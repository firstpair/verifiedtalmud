import VerifiedTalmud.Catalog
/-! 64a:1–2. Two thousands and two ten-thousands make twenty-two thousand; one short of that, the Presence departs, so one who does not procreate may cause it to depart. The first flag marks one who does not engage in procreation, the second Rabbi Eliezer’s view. He is liable to death, as Nadav and Avihu died because they had no children. -/
namespace Talmud.PresenceNeedsTwentyTwoThousand
open Catalog

def paragraph1 : List String := ["מלמד", "שאין", "השכינה", "שורה", "על", "פחות", "משני", "אלפים", "ושני", "רבבות", "מישראל", "הרי", "שהיו", "ישראל", "שני", "אלפים", "ושני", "רבבות", "חסר", "אחד", "וזה", "לא", "עסק", "בפריה", "ורביה", "לא", "נמצא", "זה", "גורם", "לשכינה", "שתסתלק", "מישראל"]
def paragraph2 : List String := ["אבא", "חנן", "אמר", "משום", "רבי", "אליעזר", "חייב", "מיתה", "שנאמר", "(במדבר", "ג,", "ד)", "ובנים", "לא", "היו", "להם", "הא", "היו", "להם", "בנים", "לא", "מתו", "אחרים", "אומרים", "גורם", "לשכינה", "שתסתלק", "מישראל", "שנאמר", "(בראשית", "יז,", "ז)", "להיות", "לך", "לאלהים", "ולזרעך", "אחריך", "בזמן", "שזרעך", "אחריך", "שכינה", "שורה", "אין", "זרעך", "אחריך", "על", "מי", "שורה", "על", "העצים", "ועל", "האבנים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev quorum : Nat := 2 * 1000 + 2 * 10000
abbrev presenceRests (count : Nat) : Bool := decide (quorum ≤ count)
abbrev liableToDeath (childless eliezerView : Bool) : Bool := childless && eliezerView

def inPassage (p : Person) : Bool :=
  if p = «abba-hanan» then decide ((words.drop 32).take 2 = ["אבא", "חנן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 35).take 3 = ["משום", "רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «abba-hanan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 6 = ["שני", "אלפים", "ושני", "רבבות", "חסר", "אחד"]) ∧
    (quorum = 22000 ∧ presenceRests (quorum - 1) = false ∧ presenceRests quorum = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «abba-hanan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 2 = ["חייב", "מיתה"]) ∧
    (liableToDeath true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PresenceNeedsTwentyTwoThousand
