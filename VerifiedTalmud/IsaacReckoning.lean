import VerifiedTalmud.Catalog
/-! 89b:5. Isaac’s plea expressed in quarter-years. Split fifty years after excluding twenty into nights and days, then halve the days once more. The final proposal divides the remainder equally. -/
namespace Talmud.IsaacReckoning
open Catalog

def plea (p : Person) (nights needs left : Nat) :=
  p = «isaac» ∧ 2*nights = 4*(70-20) ∧ 2*needs = nights ∧ nights+needs+left = 4*(70-20)
theorem balance (n d r : Nat) (h : plea «isaac» n d r) : n = 100 ∧ d = 50 ∧ r = 50 := by
  have := h.2; omega
theorem shares (n d r a b : Nat) (h : plea «isaac» n d r) (equal : a = b) (whole : a+b = r) :
    a = 25 ∧ b = 25 := by have := balance _ _ _ h; omega
theorem indivisible (n d r : Nat) (h : plea «isaac» n d r) : ¬∃ years : Nat, 4*years = r := by
  have := balance _ _ _ h; rintro ⟨k,hk⟩; omega
theorem attain : ∃ n d r, plea «isaac» n d r ∧ 25+25 = r :=
  ⟨100,50,50,by unfold plea; decide,rfl⟩

end Talmud.IsaacReckoning
