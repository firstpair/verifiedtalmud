import VerifiedTalmud.Catalog
/-! 10a:5. Track which of the two applications of voluntary dedication the question still regards as unresolved. The question leaves the concern about fulfilling the nazirite obligations in place. This comparison concerns the present stage of the argument. -/
namespace Talmud.TheOutstandingQuestionAboutVoluntaryNaziriteship
open Catalog

def words : List String := ["תינח", "נדבה", "דקרבנות", "נדבה", "דנזירות", "מאי", "איכא", "למימר"]

inductive Gift where | offering | nazir deriving DecidableEq
abbrev answered (g : Gift) := g == .offering
abbrev openQuestions := [Gift.offering,.nazir].filter (fun g => !answered g)

theorem textualCase  :
    ((words.drop 0).take 3 = ["תינח", "נדבה", "דקרבנות"] ∧
     (words.drop 3).take 5 = ["נדבה", "דנזירות", "מאי", "איכא", "למימר"]) ∧
    (openQuestions = [.nazir]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Gift) :
    ((words.drop 3).take 5 = ["נדבה", "דנזירות", "מאי", "איכא", "למימר"]) ∧
    (answered a = answered b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheOutstandingQuestionAboutVoluntaryNaziriteship
