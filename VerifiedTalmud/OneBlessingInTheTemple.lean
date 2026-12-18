import VerifiedTalmud.Catalog
/-! 40a:16. The flag says whether it is the Temple. Three. -/
namespace Talmud.OneBlessingInTheTemple
open Catalog

def words : List String := ["ובמקדש", "ברכה", "אחת", "כו'"]

abbrev blessings2578 (temple : Bool) : Nat := if temple then 1 else 3

theorem textualCase  :
    ((words.drop 0).take 3 = ["ובמקדש", "ברכה", "אחת"]) ∧
    (blessings2578 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 4 = ["ובמקדש", "ברכה", "אחת", "כו'"]) ∧
    (blessings2578 false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneBlessingInTheTemple
