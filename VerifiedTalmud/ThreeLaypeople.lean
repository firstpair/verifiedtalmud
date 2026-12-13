import VerifiedTalmud.Catalog
/-! 120b:4. The teaching extends beyond Aaron and his sons. Model the lay route by the possibility of selecting three distinct people. -/
namespace Talmud.ThreeLaypeople
open Catalog

def seats (p : Person) (n : Nat) := p = «rav-aha-b-yaakov» ∧ ∃ unused, n = 3 + unused
theorem criterion (n : Nat) : seats «rav-aha-b-yaakov» n ↔ 3 ≤ n := by
  constructor
  · rintro ⟨_,k,e⟩; omega
  · intro h; exact ⟨rfl,n-3,by omega⟩
theorem removal (n k : Nat) : seats «rav-aha-b-yaakov» (n-k) ↔ k+3 ≤ n := by rw [criterion]; omega

end Talmud.ThreeLaypeople
