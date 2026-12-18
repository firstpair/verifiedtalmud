import VerifiedTalmud.Catalog
/-! 49b:6. Measures: 1 an olive-bulk, 2 an egg-bulk. The flag selects Rabbi Yehuda’s view in the mishna. An egg-bulk; an olive-bulk does not suffice. -/
namespace Talmud.MeasureForZimmun
open Catalog

def words : List String := ["עד", "כמה", "מזמנין", "וכו':"]

abbrev zimmun2456 (yehuda : Bool) (eaten : Nat) : Bool := if yehuda then eaten ≥ 2 else eaten ≥ 1

theorem textualCase  :
    ((words.drop 0).take 3 = ["עד", "כמה", "מזמנין"]) ∧
    (zimmun2456 false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["וכו':"]) ∧
    (zimmun2456 true 1 = false ∧ zimmun2456 true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasureForZimmun
