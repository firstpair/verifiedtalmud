import VerifiedTalmud.Catalog
/-! 60a:20–21. Set the excess distance to zero inside the boundary. The model adds the two directional allowances and omits the width of the city. The continuation at 60b:1 balances the gain against the loss. Moving the origin by up to two thousand cubits preserves the total allowance in this model. -/
namespace Talmud.EruvOutskirtsBalance
open Catalog

def paragraph20 : List String := ["הנותן", "את", "עירובו", "בעיבורה", "של", "עיר", "לא", "עשה", "ולא", "כלום"]
def paragraph21 : List String := ["נתנו", "חוץ", "לתחום", "אפילו", "אמה", "אחת"]

def words : List String := paragraph20 ++ paragraph21
def context60bp1 : List String := ["מה", "שנשכר", "הוא", "מפסיד:"]
def combinedReach (shift : Nat) := (2000 + shift) + (2000 - shift)

theorem textualCase  :
    ((words.drop 0).take 10 = ["הנותן", "את", "עירובו", "בעיבורה", "של", "עיר", "לא", "עשה", "ולא", "כלום"]) ∧
    ((context60bp1.drop 0).take 4 = ["מה", "שנשכר", "הוא", "מפסיד:"] ∧ (combinedReach 0 = 4000)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) (h : d ≤ 2000) :
    ((words.drop 10).take 6 = ["נתנו", "חוץ", "לתחום", "אפילו", "אמה", "אחת"]) ∧
    ((context60bp1.drop 0).take 4 = ["מה", "שנשכר", "הוא", "מפסיד:"] ∧ (combinedReach 1 = combinedReach 0 ∧ combinedReach d = combinedReach 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold combinedReach
  omega

end Talmud.EruvOutskirtsBalance
