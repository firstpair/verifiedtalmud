import VerifiedTalmud.Catalog
/-! 59a:12. Size in handbreadths. A privilege. -/
namespace Talmud.ProjectionOfAHandbreadth
open Catalog

def words : List String := ["מתני׳", "הזיז", "עד", "טפח", "יש", "לו", "חזקה"]

abbrev privilege3398 (handbreadths : Nat) : Bool := handbreadths ≥ 1

theorem textualCase  :
    ((words.drop 0).take 4 = ["מתני׳", "הזיז", "עד", "טפח"]) ∧
    (privilege3398 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["יש", "לו", "חזקה"]) ∧
    (privilege3398 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProjectionOfAHandbreadth
