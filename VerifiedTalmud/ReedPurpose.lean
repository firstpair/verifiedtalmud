import VerifiedTalmud.Catalog

namespace Talmud.ReedPurpose
open Catalog
set_option autoImplicit false

def roof (p : Person) (large madeForRoof : Prop) :=
  (large ∨ p = «rabbi-eliezer-b-hyrcanus») ∧ madeForRoof

def susceptible (p : Person) (large madeForRoof : Prop) :=
  (large ∨ p = «rabbi-eliezer-b-hyrcanus») ∧ ¬madeForRoof

theorem compareSizes (l₁ l₂ r s : Prop) :
    (roof «rabbi-eliezer-b-hyrcanus» l₁ r ↔ roof «rabbi-eliezer-b-hyrcanus» l₂ s) ↔ (r ↔ s) := by
  simp [roof]

theorem opposed (l₁ l₂ r : Prop) :
    roof «rabbi-eliezer-b-hyrcanus» l₁ r ↔ ¬susceptible «rabbi-eliezer-b-hyrcanus» l₂ r := by
  simp [roof, susceptible]

end Talmud.ReedPurpose
