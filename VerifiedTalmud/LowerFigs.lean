import VerifiedTalmud.Catalog

namespace Talmud.LowerFigs
open Catalog
set_option autoImplicit false

def pitchers (p : Person) (u l : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (100≤u ∧ u≤l)

theorem distinguish (u l : Nat) (x : u≤l) : (100≤l ∧ ¬pitchers «rabbi-yehoshua-b-hananyah» u l) ↔ u<100 ∧ 100≤l := by
  unfold pitchers at *
  grind

theorem deficit (u l k : Nat) (x : u≤l) : pitchers «rabbi-yehoshua-b-hananyah» (u+k) (l+k) ↔ 100-u≤k := by
  unfold pitchers at *
  grind

end Talmud.LowerFigs
