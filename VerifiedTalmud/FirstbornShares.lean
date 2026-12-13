import VerifiedTalmud.Catalog
/-! 2b:6. PAYMENTS Compare the priestly portions at a common assessed value, distinct from the buyback penalty. -/
namespace Talmud.FirstbornShares
open Catalog

def due (p : Person) (receiving : Bool) (value gift : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ (if receiving then 2*gift = value else gift = value)

theorem twice (v x y : Nat) (a : due «rabbi-yehudah-b-ilai» true v x) (b : due «rabbi-yehudah-b-ilai» false v y) :
    y = x + x := by simp [due] at *; omega

theorem split (v : Nat) :
    (∃ x, due «rabbi-yehudah-b-ilai» true v x) ↔ v % 2 = 0 := by
  simp [due]
  constructor
  · rintro ⟨x,rfl⟩; omega
  · intro h; exact ⟨v/2,by omega⟩

end Talmud.FirstbornShares
