import VerifiedTalmud.Catalog
/-! 19a:14. The words “May you be consoled” could sound ominous if directed at people who came to console the High Priest. In the two proposed roles the High Priest addresses others already bereaved. The model tests this particular reading. -/
namespace Talmud.DirectionOfPriestlyConsolation
open Catalog

def words : List String := ["כשהוא", "מתנחם", "כו':", "איבעיא", "להו", "כי", "מנחם", "הוא", "אחריני", "היכי", "אמר", "להו", "ת\"ש", "והוא", "אומר", "תתנחמו", "היכי", "דמי", "אילימא", "כי", "מנחמי", "אחריני", "לדידיה", "אמר", "להו", "איהו", "תתנחמו", "נחשא", "קא", "רמי", "להו", "אלא", "כי", "מנחם", "לאחריני", "אמר", "להו", "תתנחמו", "ש\"מ:"]

def fitting (priestConsoles addresseeBereaved : Bool) : Bool := priestConsoles && addresseeBereaved

theorem textualCase  :
    ((words.drop 18).take 5 = ["אילימא", "כי", "מנחמי", "אחריני", "לדידיה"] ∧
     (words.drop 27).take 4 = ["נחשא", "קא", "רמי", "להו"]) ∧
    (fitting false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (priestConsoles addresseeBereaved : Bool) :
    ((words.drop 31).take 7 = ["אלא", "כי", "מנחם", "לאחריני", "אמר", "להו", "תתנחמו"]) ∧
    (fitting priestConsoles addresseeBereaved = true ↔ priestConsoles = true ∧ addresseeBereaved = true) := by
  refine ⟨by decide, ?_⟩
  cases priestConsoles <;> cases addresseeBereaved <;> decide

end Talmud.DirectionOfPriestlyConsolation
