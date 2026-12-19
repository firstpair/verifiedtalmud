import VerifiedTalmud.Catalog
/-! 71a:8. Clause. One kind, two dishes. -/
namespace Talmud.OneKindTwoDishes
open Catalog

def words : List String := ["מדסיפא", "מין", "אחד", "ושני", "תמחויין"]

abbrev dishes5179 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 1 = ["מדסיפא"]) ∧
    (dishes5179 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["מין", "אחד", "ושני", "תמחויין"]) ∧
    (dishes5179 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneKindTwoDishes
