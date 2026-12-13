import VerifiedTalmud.Catalog
/-! 70a:6-9. Rava’s question in whole units. An exact half of the whole has emerged. Test the two ways of counting a positive remainder of a partly emerged limb. -/
namespace Talmud.HalfAndMajorityOfLimb
open Catalog

def majority (p : Person) (outside whole : Nat) := p = «rava» ∧ whole < 2 * outside

theorem threshold (half rest : Nat) :
    majority «rava» (half + rest) (2 * half) ↔ 0 < rest := by
  simp [majority]

theorem exampleCase  :
    majority «rava» 3 5 ∧ ¬ majority «rava» 5 10 ∧ majority «rava» (5+2) 10 := by exact ⟨⟨rfl,by decide⟩, fun h => by have := h.2; omega, ⟨rfl,by decide⟩⟩

end Talmud.HalfAndMajorityOfLimb
