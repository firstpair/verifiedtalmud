import VerifiedTalmud.Catalog
/-! 21b:21–24. In the proposed reading before Abaye, compare a fragment with no accompanying blood and a tube carrying definite menstrual blood. The split flag concerns only the fragment. The smooth fragment gives the same negative ruling. The split fragment and the tube produce opposite disagreements. Abaye then challenges the proposal. -/
namespace Talmud.EliezerSplitCase
open Catalog

def paragraph21 : List String := ["ר'", "אליעזר", "היינו", "תנא", "קמא", "אימא", "שרבי", "אליעזר", "אומר", "בבשרה", "ולא", "בשפיר", "ולא", "בחתיכה"]
def paragraph22 : List String := ["וחכמים", "אומרים", "אין", "זה", "דם", "נדה", "אלא", "דם", "חתיכה", "תנא", "קמא", "נמי", "טהורי", "מטהר", "אלא", "דפלי", "פלויי", "איכא", "בינייהו"]
def paragraph23 : List String := ["תנא", "קמא", "סבר", "בבשרה", "ולא", "בשפיר", "ולא", "בחתיכה", "והוא", "הדין", "לשפופרת", "והני", "מילי", "היכא", "דשיעא", "אבל", "פלי", "פלויי", "טמאה", "מאי", "טעמיה", "בבשרה", "קרינא", "ביה"]
def paragraph24 : List String := ["ואתו", "רבנן", "למימר", "אף", "על", "גב", "דפלי", "פלויי", "אין", "זה", "דם", "נדה", "אלא", "דם", "חתיכה", "הא", "דם", "נדה", "ודאי", "טמא", "ואפילו", "בשפופרת", "נמי"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev firstView (split tube : Bool) := split = true ∧ tube = false
abbrev sagesView (tube : Bool) := tube = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  false

theorem textualCase (split tube : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 3 = ["שרבי", "אליעזר", "אומר"] ∧
     (words.drop 48).take 4 = ["אבל", "פלי", "פלויי", "טמאה"] ∧
     (words.drop 60).take 5 = ["אף", "על", "גב", "דפלי", "פלויי"]) ∧
    ((firstView split tube ∧ ¬ sagesView tube) ↔ split = true ∧ tube = false) := by
  refine ⟨by decide, ?_⟩
  cases split <;> cases tube <;> decide

theorem consequence (split tube : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 41).take 3 = ["והוא", "הדין", "לשפופרת"] ∧
     (words.drop 77).take 3 = ["ואפילו", "בשפופרת", "נמי"]) ∧
    ((firstView split tube ↔ sagesView tube) ↔ split = false ∧ tube = false) := by
  refine ⟨by decide, ?_⟩
  cases split <;> cases tube <;> decide

end Talmud.EliezerSplitCase
