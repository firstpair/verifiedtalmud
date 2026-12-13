import VerifiedTalmud.Catalog

namespace Talmud.ClothingContact
open Catalog
set_option autoImplicit false

def award (p : Person) (b c : Prop) (n : Nat) := p=«rav-pappa» ∧ (b ∧ n=400 ∨ ¬b ∧ c ∧ n=0)

theorem contrast (b c : Prop) (n : Nat) (x : award «rav-pappa» b c n) : (0<n ↔ b) ∧ (n=0 → c) := by
  unfold award at *
  grind

theorem clothes (b c : Prop) (n : Nat) (x : award «rav-pappa» b c n) : (award «rav-pappa» b (¬c) n ↔ b) := by
  unfold award at *
  grind

end Talmud.ClothingContact
