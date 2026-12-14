import VerifiedTalmud.Catalog
/-! 73b:10. The first flag marks the same kind, the second that it imparts flavor; with the same kind any amount forbids. Only when it imparts flavor. -/
namespace Talmud.SameKindAnyAmount
open Catalog

def words : List String := ["זה", "הכלל", "מין", "במינו", "במשהו", "שלא", "במינו", "בנותן", "טעם:"]

abbrev forbidsMixture (sameKind impartsFlavor : Bool) : Bool := sameKind || impartsFlavor

theorem textualCase  :
    ((words.drop 2).take 3 = ["מין", "במינו", "במשהו"]) ∧
    (forbidsMixture true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["שלא", "במינו", "בנותן"]) ∧
    (forbidsMixture false true = true ∧ forbidsMixture false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SameKindAnyAmount
