import VerifiedTalmud.Catalog
/-! 8:9:2. VALUATION Use the per-barrel reading of the English witness. The two quoted lots have the same count. -/
namespace Talmud.BarrelShares
open Catalog

def proposal (asker respondent : Person) (n m x y : Nat) :=
  asker = «rabbi-yirmeyah» ∧ respondent = «rav-zera» ∧ x = n*20 ∧ y = m*10

theorem equalValue (n m x y : Nat) (h : proposal «rabbi-yirmeyah» «rav-zera» n m x y) : x = y ↔ m = 2*n := by
  unfold proposal at h; omega

theorem hundred (x y : Nat) (h : proposal «rabbi-yirmeyah» «rav-zera» 100 100 x y) :
    x - y = 1000 ∧ x = 2*y := by unfold proposal at h; omega

theorem transfer (n : Nat) (h : n ≤ 100) :
    (∃ x, proposal «rabbi-yirmeyah» «rav-zera» (100-n) (100+n) x x) ↔ 3*n = 100 := by
  constructor
  · rintro ⟨x,k⟩; unfold proposal at k; omega
  · intro k; omega

end Talmud.BarrelShares
