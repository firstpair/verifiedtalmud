import VerifiedTalmud.Catalog

namespace Talmud.VineyardBelts
open Catalog
set_option autoImplicit false

def belts (p : Person) (n : Nat) (f b : Prop) := p=«rabbi-elazar-b-pedat» ∧ (4<n ∧ n<16 ∧ n≠8 ∧ f ∧ (b ↔ n<8))

theorem outer (n : Nat) (f b : Prop) (x : belts «rabbi-elazar-b-pedat» n f b) : (f ∧ ¬b ↔ 8<n) ∧ (b → f) := by
  unfold belts at *
  grind

theorem move (n k : Nat) (x : belts «rabbi-elazar-b-pedat» n True True) : (belts «rabbi-elazar-b-pedat» (n+k) True False ↔ 8-n<k ∧ k<16-n) := by
  unfold belts at *
  grind

end Talmud.VineyardBelts
