import VerifiedTalmud.Catalog
/-! 95b:7. The meat remained under observation. Without the second suggestion neither candidate applies. The proposed omen explanation is questioned immediately afterward. The model tests these two suggestions alone. -/
namespace Talmud.CandidateExplanationsForAbstention
open Catalog

def words : List String := ["מ\"ט", "אי", "משום", "איעלומי", "הא", "לא", "איעלים", "אלא", "דנחיש"]

abbrev candidate593 (unseen omen : Bool) := unseen || omen

theorem textualCase  :
    ((words.drop 1).take 6 = ["אי", "משום", "איעלומי", "הא", "לא", "איעלים"]) ∧
    (candidate593 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 7).take 2 = ["אלא", "דנחיש"]) ∧
    (candidate593 false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.CandidateExplanationsForAbstention
