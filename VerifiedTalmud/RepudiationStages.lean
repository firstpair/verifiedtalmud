import VerifiedTalmud.Catalog

namespace Talmud.RepudiationStages
open Catalog
set_option autoImplicit false

def stages (p : Person) (b c m : Nat) (z r : Prop) := p=«rav-zera» ∧ (b≤c ∧ (z ↔ b<m) ∧ (r ↔ c<m))

theorem difference (b c m : Nat) (z r : Prop) (x : stages «rav-zera» b c m z r) : (r → z) ∧ (¬(z ↔ r) ↔ b<m ∧ m≤c) := by
  unfold stages at *
  grind

theorem delay (b c m k : Nat) (z r : Prop) (x : stages «rav-zera» b c m z r) : stages «rav-zera» b (c+k) m z (r ∧ c+k<m) := by
  unfold stages at *
  grind

end Talmud.RepudiationStages
