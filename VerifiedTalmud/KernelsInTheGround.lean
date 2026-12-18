import VerifiedTalmud.Catalog
/-! 57a:1. Whether the omer permits them is asked. It stands. -/
namespace Talmud.KernelsInTheGround
open Catalog

def words : List String := ["מהו", "למינקט", "ומיכל", "מינייהו", "כמאן", "דשדיין", "בכדא", "דמי", "ושרינהו", "עומר", "או", "דלמא", "בטלינהו", "אגב", "ארעא", "תיקו"]

abbrev resolved2733 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["מהו", "למינקט", "ומיכל", "מינייהו"]) ∧
    (resolved2733 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 1 = ["תיקו"]) ∧
    (resolved2733 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KernelsInTheGround
