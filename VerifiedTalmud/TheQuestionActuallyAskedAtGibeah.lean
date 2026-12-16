import VerifiedTalmud.Catalog
/-! 73b:5. The adjacent answer distinguishes an instruction from a prediction of success. List the three occasions as prediction and outcome. Only the last contains the assurance in question. For the first two occasions the objection would require that success was promised. The answer denies that premise. -/
namespace Talmud.TheQuestionActuallyAskedAtGibeah
open Catalog

def words : List String := ["וא\"ת", "בגבעת", "בנימין", "מפני", "מה", "לא", "השלימו"]

abbrev failed340 (prediction success : Bool) := prediction && !success
abbrev record340 := [(false,false),(false,false),(true,true)]

theorem textualCase  :
    ((words.drop 1).take 6 = ["בגבעת", "בנימין", "מפני", "מה", "לא", "השלימו"]) ∧
    ((record340.filter (fun p => p.1)).length = 1 ∧ record340.all (fun p => !(failed340 p.1 p.2)) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 3).take 4 = ["מפני", "מה", "לא", "השלימו"]) ∧
    (failed340 p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheQuestionActuallyAskedAtGibeah
