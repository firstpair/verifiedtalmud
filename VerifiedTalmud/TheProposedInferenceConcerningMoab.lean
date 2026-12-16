import VerifiedTalmud.Catalog
/-! 38b:1. The inference from Midian on 38a assumes that a rule concerning assistance extends to the principal party, Moab. The line is a question. The extension is independently necessary. The response that follows rejects the proposed application. -/
namespace Talmud.TheProposedInferenceConcerningMoab
open Catalog

def words : List String := ["מואבים", "עצמן", "לא", "כל", "שכן"]

abbrev proposed542 (lesser extension : Bool) := lesser && extension

theorem textualCase  :
    ((words.drop 0).take 5 = ["מואבים", "עצמן", "לא", "כל", "שכן"]) ∧
    (proposed542 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 0).take 5 = ["מואבים", "עצמן", "לא", "כל", "שכן"]) ∧
    (proposed542 true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheProposedInferenceConcerningMoab
