import VerifiedTalmud.Catalog
/-! 100a:1. They did not permit a raven for us; they only repeat what the Torah states. The first flag marks permitting the raven, the second forbidding the dove. Nor did they forbid a dove; either would have been a new ruling, and neither happened. -/
namespace Talmud.NeitherRavenPermittedNorDoveForbidden
open Catalog

def words : List String := ["לא", "שרו", "לן", "עורבא", "ולא", "אסרו", "לן", "יונה"]

abbrev newRuling (permitsRaven forbidsDove : Bool) : Bool := permitsRaven || forbidsDove

theorem textualCase (d : Bool) :
    ((words.drop 0).take 4 = ["לא", "שרו", "לן", "עורבא"]) ∧
    (newRuling false false = false ∧ newRuling true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    ((words.drop 4).take 4 = ["ולא", "אסרו", "לן", "יונה"]) ∧
    (newRuling r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NeitherRavenPermittedNorDoveForbidden
