import VerifiedTalmud.Catalog
/-! 47b:1. For the additional lobe on the back, take one myrtle leaf as the comparison size. No inference is made about smaller growths. Assuming the disqualification persists for larger lobes in that location, all nonnegative increments preserve coverage. -/
namespace Talmud.TheMyrtleLeafOnTheBack
open Catalog

def words : List String := ["אבל", "אגבה", "אפילו", "כטרפא", "דאסא", "טרפה"]

abbrev covered400 (back : Bool) (size leaf : Nat) := back = true ∧ leaf ≤ size

theorem textualCase (n : Nat) :
    ((words.drop 0).take 6 = ["אבל", "אגבה", "אפילו", "כטרפא", "דאסא", "טרפה"]) ∧
    (covered400 true n n) := by
  refine ⟨by decide, ?_⟩
  simp [covered400]

theorem consequence (n d : Nat) :
    ((words.drop 2).take 4 = ["אפילו", "כטרפא", "דאסא", "טרפה"]) ∧
    (covered400 true (n+d) n) := by
  refine ⟨by decide, ?_⟩
  simp [covered400]

end Talmud.TheMyrtleLeafOnTheBack
