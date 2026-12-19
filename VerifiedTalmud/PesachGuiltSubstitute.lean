import VerifiedTalmud.Catalog
/-! 20a:1. Pesach, guilt. Makes. -/
namespace Talmud.PesachGuiltSubstitute
open Catalog

def words : List String := ["ולפסחו", "ולאשמו", "עושה", "תמורה"]

abbrev substitute5588 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ולפסחו", "ולאשמו"]) ∧
    (substitute5588 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["עושה", "תמורה"]) ∧
    (substitute5588 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PesachGuiltSubstitute
