import VerifiedTalmud.Catalog
/-! 8a:11. Assume obtaining a missing reed would delay immersion beyond its appointed time. Rabbi Yosei treats the time as obligatory. The conclusion gives both parties in the second dispute the same timing premise. Neither can be distinguished by permission to wait on this ground. -/
namespace Talmud.TwoDisputesAndTimelyImmersion
open Catalog

def words : List String := ["וקיימא", "לן", "דבטבילה", "בזמנה", "מצוה", "קא", "מיפלגי", "דתנא", "קמא", "סבר", "לא", "אמרינן", "טבילה", "בזמנה", "מצוה.", "ורבי", "יוסי", "סבר", "אמרינן", "טבילה", "בזמנה", "מצוה", "אלא", "דכולי", "עלמא", "להני", "תנאי", "אמרינן", "טבילה", "בזמנה", "מצוה"]

abbrev wait1292 (timely reedAbsent : Bool) := timely = false ∧ reedAbsent = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 1 = ["יוסי"]) else
  false

theorem textualCase (absent : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 8 = ["דתנא", "קמא", "סבר", "לא", "אמרינן", "טבילה", "בזמנה", "מצוה."] ∧
     (words.drop 15).take 7 = ["ורבי", "יוסי", "סבר", "אמרינן", "טבילה", "בזמנה", "מצוה"]) ∧
    ((wait1292 false absent ∧ ¬ wait1292 true absent) ↔ absent = true) := by
  refine ⟨by decide, ?_⟩
  cases absent <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 9 = ["אלא", "דכולי", "עלמא", "להני", "תנאי", "אמרינן", "טבילה", "בזמנה", "מצוה"]) ∧
    ((a = true ∧ b = true) → (wait1292 a true ↔ wait1292 b true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoDisputesAndTimelyImmersion
