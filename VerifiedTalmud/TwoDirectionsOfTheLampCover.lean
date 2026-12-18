import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 88b:15. Follow Elazar son of Tzadok’s description. The numbered identity is unresolved. The model identifies the end mentioned for each task. The second clause names the head. Switching tasks always exchanges the two endpoints. -/
namespace Talmud.TwoDirectionsOfTheLampCover
open Catalog

def words : List String := ["ומאן", "חכמים", "ר'", "אלעזר", "הוא", "דתניא", "רבי", "אלעזר", "ברבי", "צדוק", "אומר", "כמין", "טס", "של", "זהב", "היה", "לה", "על", "גבה", "כשהוא", "מטיבה", "דוחקו", "כלפי", "פיה", "כשהוא", "נותן", "בה", "שמן", "דוחקו", "כלפי", "ראשה"]

inductive EndPoint where | mouth | head deriving DecidableEq
abbrev side (addingOil : Bool) := if addingOil then EndPoint.head else EndPoint.mouth


def participant (p : Person) : Bool :=
  if p = «elazar-ben-tzadok-unspecified» then decide ((words.drop 6).take 4 = ["רבי", "אלעזר", "ברבי", "צדוק"]) else
  false

theorem textualCase  :
    (participant «elazar-ben-tzadok-unspecified» = true) ∧
    (((words.drop 19).take 5 = ["כשהוא", "מטיבה", "דוחקו", "כלפי", "פיה"]) ∧
    (side false = .mouth)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (participant «elazar-ben-tzadok-unspecified» = true) ∧
    (((words.drop 24).take 7 = ["כשהוא", "נותן", "בה", "שמן", "דוחקו", "כלפי", "ראשה"]) ∧
    (side true = .head ∧ side o ≠ side (!o))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoDirectionsOfTheLampCover
