import VerifiedTalmud.Catalog
/-! 75a:4. Use the aligned explanation that the intervening placement is the flour. Count oil placements separately from the subsequent removal of the handful. -/
namespace Talmud.OilBeforeFlourAndAfterBreaking
open Catalog

def words : List String := ["כיצד", "עושה", "נותן", "שמן", "בכלי", "קודם", "לעשייתן", "ונותנה", "ונותן", "שמן", "עליה", "ובוללה", "ולשה", "ואופה", "ופותתה", "ונותן", "עליה", "שמן", "וקומץ"]

inductive Act where | oil | flour | mix | knead | bake | breakUp | handful deriving DecidableEq
abbrev steps := [Act.oil,.flour,.oil,.mix,.knead,.bake,.breakUp,.oil,.handful]

theorem textualCase  :
    ((words.drop 2).take 10 = ["נותן", "שמן", "בכלי", "קודם", "לעשייתן", "ונותנה", "ונותן", "שמן", "עליה", "ובוללה"]) ∧
    (steps.take 4 = [.oil,.flour,.oil,.mix] ∧ (steps.take 4).count .oil = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["ולשה", "ואופה", "ופותתה", "ונותן", "עליה", "שמן", "וקומץ"]) ∧
    (steps.count .oil = 3 ∧ steps.drop (steps.idxOf .breakUp + 1) = [.oil,.handful]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilBeforeFlourAndAfterBreaking
