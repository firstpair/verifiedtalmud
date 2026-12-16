import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 61b:8. Measure along the chosen direction in cubits. Taking the deposit itself as origin, moving farther into the synagogue shifts the endpoint by the same amount. Restrict to points ahead of both placements. The gain consists exactly of the interval beyond the previous endpoint through the new one. -/
namespace Talmud.MovingTheEiruvInsideTheSynagogue
open Catalog

def words : List String := ["מר", "יהודה", "אשכחינהו", "לבני", "מברכתא", "דקא", "מותבי", "עירובייהו", "בבי", "כנישתא", "דבי", "אגובר", "אמר", "להו", "גוו", "ביה", "טפי", "כי", "היכי", "דלישתרי", "לכו", "טפי"]

abbrev endpoint167 (place : Nat) := place + 2000
abbrev reachable167 (place target : Nat) := place ≤ target ∧ target ≤ endpoint167 place

def inPassage (p : Person) : Bool :=
  if p = «mar-yehuda» then decide ((words.drop 0).take 2 = ["מר", "יהודה"]) else
  false

theorem textualCase (p d : Nat) :
    (inPassage «mar-yehuda» = true ∧
     (words.drop 0).take 5 = ["מר", "יהודה", "אשכחינהו", "לבני", "מברכתא"] ∧
     (words.drop 14).take 8 = ["גוו", "ביה", "טפי", "כי", "היכי", "דלישתרי", "לכו", "טפי"]) ∧
    (endpoint167 (p+d) = endpoint167 p + d) := by
  refine ⟨by decide, ?_⟩
  unfold endpoint167
  omega

theorem consequence (p d t : Nat) :
    (inPassage «mar-yehuda» = true ∧
     (words.drop 14).take 8 = ["גוו", "ביה", "טפי", "כי", "היכי", "דלישתרי", "לכו", "טפי"]) ∧
    (p+d ≤ t → ((reachable167 (p+d) t ∧ ¬ reachable167 p t) ↔ endpoint167 p < t ∧ t ≤ endpoint167 (p+d))) := by
  refine ⟨by decide, ?_⟩
  unfold reachable167 endpoint167
  omega

end Talmud.MovingTheEiruvInsideTheSynagogue
