import VerifiedTalmud.Catalog
/-! 31a:2–3. The flag says whose view; forbidden. Permitted. -/
namespace Talmud.BothCausesEliezerForbids
open Catalog

def paragraph2 : List String := ["ובהא", "פליגי", "דר'", "אליעזר", "סבר", "זה", "וזה", "גורם", "אסור", "ורבנן", "סברי", "זה", "וזה", "גורם", "מותר"]
def paragraph3 : List String := ["למ\"ד", "טריפה", "אינה", "חיה", "משכחת", "לה", "כגון", "שעיברה", "ולבסוף", "נטרפה", "ובהא", "פליגי", "דר'", "אליעזר", "סבר", "עובר", "ירך", "אמו", "הוא", "ורבנן", "סברי", "עובר", "לאו", "ירך", "אמו", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev forbidden4795 (eliezer : Bool) : Bool := eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["דר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 7 = ["דר'", "אליעזר", "סבר", "זה", "וזה", "גורם", "אסור"]) ∧
    (forbidden4795 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 6 = ["ורבנן", "סברי", "זה", "וזה", "גורם", "מותר"]) ∧
    (forbidden4795 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothCausesEliezerForbids
