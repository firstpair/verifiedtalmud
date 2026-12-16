import VerifiedTalmud.Catalog
/-! 96a:14. The objection continues on 96b with Rabbi Yosei’s allowance of voluntary observance. Michal’s practice is compatible with either hypothesis in this comparison. Restrict attention to the two candidate explanations. If voluntary performance is ruled out, only obligation explains the absence of protest. -/
namespace Talmud.PermissionWithoutAnObligation
open Catalog

def words : List String := ["ודילמא", "סבר", "לה"]

abbrev unopposed605 (obligatory voluntaryAllowed : Bool) := obligatory || voluntaryAllowed

theorem textualCase  :
    ((words.drop 0).take 3 = ["ודילמא", "סבר", "לה"]) ∧
    (unopposed605 true false = unopposed605 false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 0).take 3 = ["ודילמא", "סבר", "לה"]) ∧
    (unopposed605 o false = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PermissionWithoutAnObligation
