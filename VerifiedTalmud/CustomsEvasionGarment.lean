import VerifiedTalmud.Catalog
/-! 113a:16. A true flag selects the permissive opinion reported in the baraita. The names appear there only in abbreviated form and are not assigned here. The opinions are stated as a flat prohibition and a flat permission. -/
namespace Talmud.CustomsEvasionGarment
open Catalog

def words : List String := ["איכא", "דמתני", "לה", "אהא", "לא", "ילבש", "אדם", "כלאים", "אפי'", "על", "גבי", "עשרה", "בגדים", "להבריח", "בו", "את", "המכס", "מתני'", "דלא", "כר\"ע", "דתניא", "אסור", "להבריח", "את", "המכס", "ר\"ש", "אומר", "משום", "ר\"ע", "מותר", "להבריח", "את", "המכס"]

abbrev evasionPermitted (permissive : Bool) := permissive

theorem textualCase (p : Bool) :
    ((words.drop 4).take 4 = ["לא", "ילבש", "אדם", "כלאים"] ∧
     (words.drop 21).take 4 = ["אסור", "להבריח", "את", "המכס"]) ∧
    (evasionPermitted p = false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 29).take 4 = ["מותר", "להבריח", "את", "המכס"]) ∧
    (evasionPermitted a = evasionPermitted b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CustomsEvasionGarment
