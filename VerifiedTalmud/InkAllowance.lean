import VerifiedTalmud.Catalog
/-! 8:3:4. MEASURE The additional amount needed for a vessel is left unspecified. Measure in integral units with two units of usable ink required. -/
namespace Talmud.InkAllowance
open Catalog

def enough (p : Person) (extra amount : Nat) := p = «rabbi-yirmeyah» ∧ 2 + extra ≤ amount

theorem gap (x n : Nat) :
    (enough «rabbi-yirmeyah» 0 n ∧ ¬enough «rabbi-yirmeyah» x n) ↔ 2 ≤ n ∧ n < x+2 := by
  simp [enough]; omega

theorem distinguish (x : Nat) :
    (∃ n, enough «rabbi-yirmeyah» 0 n ∧ ¬enough «rabbi-yirmeyah» x n) ↔ x > 0 := by
  simp only [gap]
  constructor
  · rintro ⟨n,h,k⟩; omega
  · intro h; exact ⟨2,by omega,by omega⟩

end Talmud.InkAllowance
