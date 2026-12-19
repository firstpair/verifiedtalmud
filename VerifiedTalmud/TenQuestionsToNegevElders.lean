import VerifiedTalmud.Catalog
/-! 31b:15. Ten. Negev elders. -/
namespace Talmud.TenQuestionsToNegevElders
open Catalog

def words : List String := ["עשרה", "דברים", "שאל", "אלכסנדרוס", "מוקדון", "את", "זקני", "הנגב", "אמר", "להן"]

abbrev questions4540 : Nat := 10

theorem textualCase  :
    ((words.drop 0).take 3 = ["עשרה", "דברים", "שאל"]) ∧
    (questions4540 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["את", "זקני", "הנגב", "אמר", "להן"]) ∧
    (questions4540 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenQuestionsToNegevElders
