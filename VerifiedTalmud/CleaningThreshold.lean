import VerifiedTalmud.Catalog

namespace Talmud.CleaningThreshold
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 9:5:1.
MODELING: Treat cleaning a small cloth and treating a stain as distinct tasks requiring symbolic natural amounts of a given cleaning agent. Do not assume the combining rule for spices extends to detergents. -/

def required (p : Option Person) (cloth stain : Nat) :=
  if p=some «rabbi-yehudah-b-ilai» then stain else cloth

theorem both (c s a b : Nat) : (required none c s ≤ a+b ∧ required (some «rabbi-yehudah-b-ilai») c s ≤ a+b) ↔ max (c-a) (s-a) ≤ b := by
  simp [required] <;> omega

theorem separate (c s : Nat) : (∃ a, required (some «rabbi-yehudah-b-ilai») c s≤a ∧ a<required none c s) ↔ s<c := by
  simp [required]
  constructor
  · rintro ⟨a,h⟩; omega
  · intro h; exact ⟨s,by omega⟩

end Talmud.CleaningThreshold
