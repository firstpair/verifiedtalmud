import VerifiedTalmud.Catalog
/-! 62a:3. Measure positions along an approach by distance from a common point inside. Removing at the four-cubit boundary meets the rule, but any shorter interval falls short. The covered case still requires removal. Waiting until the entrance would contradict this distance test at every location. -/
namespace Talmud.CoveredWritingAndTheFourCubits
open Catalog

def words : List String := ["והרי", "תפילין", "דמחופה", "עור", "ותניא", "הנכנס", "לבית", "הכסא", "חולץ", "תפילין", "ברחוק", "ארבע", "אמות", "ונכנס"]

abbrev complies245 (removed distance : Nat) := distance + 4 ≤ removed

theorem textualCase (door d : Nat) :
    ((words.drop 8).take 6 = ["חולץ", "תפילין", "ברחוק", "ארבע", "אמות", "ונכנס"]) ∧
    (complies245 (door + 4) door ∧ (d < 4 → ¬ complies245 (door + d) door)) := by
  refine ⟨by decide, ?_⟩
  unfold complies245
  omega

theorem consequence (door : Nat) :
    ((words.drop 0).take 4 = ["והרי", "תפילין", "דמחופה", "עור"] ∧
     (words.drop 8).take 2 = ["חולץ", "תפילין"]) ∧
    (¬ complies245 door door) := by
  refine ⟨by decide, ?_⟩
  unfold complies245
  omega

end Talmud.CoveredWritingAndTheFourCubits
