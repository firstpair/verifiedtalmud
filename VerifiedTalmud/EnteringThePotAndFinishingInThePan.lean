import VerifiedTalmud.Catalog
/-! 51a:10–12. Use the two cooking paths assumed by the baraita. A pot-only dish witnesses failure of the converse. In the two paths the pan is always the finishing vessel when present. -/
namespace Talmud.EnteringThePotAndFinishingInThePan
open Catalog

def paragraph10 : List String := ["מתני'", "הנודר", "ממעשה", "קדרה", "אין", "אסור", "אלא", "ממעשה", "רתחתא", "אמר", "קונם", "היורד", "לקדרה", "שאני", "טועם", "אסור", "בכל", "הנעשה", "בקדרה:"]
def paragraph11 : List String := ["גמ'", "תניא", "הנודר", "מן", "היורד", "לקדרה", "אסור", "ביורד", "לאלפס", "שכבר", "ירד", "לקדרה", "קודם", "שיורד", "לאלפס", "מן", "היורד", "לאלפס", "מותר", "ביורד", "לקדרה", "מן", "הנעשה", "בקדרה", "מותר", "בנעשה", "באלפס", "מן", "הנעשה", "באלפס", "מותר", "בנעשה", "בקדרה"]
def paragraph12 : List String := ["הנודר", "מן", "היורד", "לתנור", "אין", "אסור", "אלא", "בפת", "ואם", "אמר", "כל", "מעשה", "תנור", "עלי", "אסור", "בכל", "הנעשים", "בתנור:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
inductive Dish61 where | potOnly | potThenPan deriving DecidableEq
open Dish61
abbrev entersPot61 (d : Dish61) := d = potOnly ∨ d = potThenPan
abbrev entersPan61 (d : Dish61) := d = potThenPan
abbrev madeInPot61 (d : Dish61) := d = potOnly

theorem textualCase (d : Dish61) :
    ((words.drop 21).take 13 = ["הנודר", "מן", "היורד", "לקדרה", "אסור", "ביורד", "לאלפס", "שכבר", "ירד", "לקדרה", "קודם", "שיורד", "לאלפס"]) ∧
    ((entersPan61 d → entersPot61 d) ∧ entersPot61 potOnly ∧ ¬ entersPan61 potOnly) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Dish61) :
    ((words.drop 40).take 12 = ["מן", "הנעשה", "בקדרה", "מותר", "בנעשה", "באלפס", "מן", "הנעשה", "באלפס", "מותר", "בנעשה", "בקדרה"]) ∧
    (madeInPot61 d ↔ ¬ entersPan61 d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.EnteringThePotAndFinishingInThePan
