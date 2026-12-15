import VerifiedTalmud.Catalog
/-! 44b:1–2. The first flag says he is doing a mitzva, the second that he is therefore exempt from other mitzvot (such as giving a coin to a pauper). That exemption is his benefit. They all accept Rav Yosef’s rule and differ only whether the lender performs a mitzva; if not, he is no paid bailee. -/
namespace Talmud.FinderLikeAPaidBailee
open Catalog

def paragraph1 : List String := ["ורב", "יוסף", "אמר", "כשומר", "שכר", "דמי"]
def paragraph2 : List String := ["לימא", "דרב", "יוסף", "תנאי", "היא", "לא", "בשומר", "אבידה", "דכולי", "עלמא", "אית", "להו", "דרב", "יוסף", "והכא", "במלוה", "צריך", "למשכון", "קא", "מיפלגי", "מר", "סבר", "מצוה", "קא", "עביד", "ומר", "סבר", "לאו", "מצוה", "קא", "עביד"]

def words : List String := paragraph1 ++ paragraph2
abbrev paidBaileeStatus (doingMitzva exemptFromOthers : Bool) : Bool := doingMitzva && exemptFromOthers

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["ורב", "יוסף", "אמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 3 = ["כשומר", "שכר", "דמי"]) ∧
    (paidBaileeStatus true true = true ∧ paidBaileeStatus m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 26).take 5 = ["מר", "סבר", "מצוה", "קא", "עביד"]) ∧
    (paidBaileeStatus false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FinderLikeAPaidBailee
