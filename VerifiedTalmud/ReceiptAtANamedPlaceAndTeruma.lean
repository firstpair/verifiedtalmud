import VerifiedTalmud.Catalog
/-! 65a:15. Fix no place condition. Track continued permission to eat teruma before the document reaches the woman. For designated receipt, arrival now means reaching the named place. The rule addresses eating and does not establish the exact instant of divorce. -/
namespace Talmud.ReceiptAtANamedPlaceAndTeruma
open Catalog

def words : List String := ["מתני׳", "הבא", "לי", "גיטי", "אוכלת", "בתרומה", "עד", "שיגיע", "גט", "לידה", "התקבל", "לי", "גיטי", "אסורה", "לאכול", "בתרומה", "מיד", "התקבל", "לי", "גיטי", "במקום", "פלוני", "אוכלת", "בתרומה", "עד", "שיגיע", "גט", "לאותו", "מקום", "ר\"א", "אוסר", "מיד:"]

abbrev mayEat (receipt designated elazar reached : Bool) := !reached && (!receipt || (designated && !elazar))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 29).take 1 = ["ר\"א"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 1).take 9 = ["הבא", "לי", "גיטי", "אוכלת", "בתרומה", "עד", "שיגיע", "גט", "לידה"] ∧
     (words.drop 10).take 7 = ["התקבל", "לי", "גיטי", "אסורה", "לאכול", "בתרומה", "מיד"]) ∧
    (mayEat false false e false = true ∧ mayEat true false e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 17).take 15 = ["התקבל", "לי", "גיטי", "במקום", "פלוני", "אוכלת", "בתרומה", "עד", "שיגיע", "גט", "לאותו", "מקום", "ר\"א", "אוסר", "מיד:"]) ∧
    (mayEat true true false r ≠ mayEat true true true r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReceiptAtANamedPlaceAndTeruma
