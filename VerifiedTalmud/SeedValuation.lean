import VerifiedTalmud.Catalog
import VerifiedTalmud.JubileeField
/-! 25a:6–8. Levi’s intermediate rate standardizes measurement by seed required, not amount harvested. In the model a unit of area has medium capacity one kor of seed. Exclude irregular terrain and any owner’s surcharge. -/
namespace Talmud.SeedValuation
open Catalog

open JubileeField
def assess (authority : Person) (years area _harvest price : Nat) :=
  authority = «levi-b-sisi» ∧ price = area * basePrice years

theorem harvestIndependent (y a h k p : Nat) :
    assess «levi-b-sisi» y a h p ↔ assess «levi-b-sisi» y a k p := Iff.rfl

theorem uniqueArea (y a b h k p : Nat) (x : assess «levi-b-sisi» y a h p)
    (z : assess «levi-b-sisi» y b k p) : a = b := by
  have pos : 0 < basePrice y := by unfold basePrice; split <;> omega
  exact Nat.eq_of_mul_eq_mul_right pos (x.2.symm.trans z.2)

theorem beforeJubilee (a h p q : Nat) (x : assess «levi-b-sisi» 1 a h p)
    (z : assess «levi-b-sisi» 2 a h q) : p - q = a * 2302 := by
  rw [x.2, z.2, ← Nat.mul_sub]
  rfl

end Talmud.SeedValuation
