import VerifiedTalmud.Catalog
/-! 67b:1. Yes. One. -/
namespace Talmud.OneDeath
open Catalog

def words : List String := ["מיתה", "אחת"]

abbrev deaths4675 : Nat := 1

theorem textualCase  :
    ((words.drop 0).take 1 = ["מיתה"]) ∧
    (deaths4675 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["אחת"]) ∧
    (deaths4675 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneDeath
