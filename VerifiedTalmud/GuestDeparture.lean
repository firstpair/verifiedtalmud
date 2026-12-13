import VerifiedTalmud.Catalog

namespace Talmud.GuestDeparture
open Catalog
set_option autoImplicit false

def leave (p : Person) (h w t f : Prop) := (p=«rav» ∨ p=«shmuel-(amora)») ∧ (h ∨ w ∨ t ∧ f)

theorem disputed (h w t f : Prop) : (leave «shmuel-(amora)» h w t f ∧ ¬ leave «rav» h w t (¬f)) ↔ ¬h ∧ ¬w ∧ t ∧ f := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold leave at *
  grind

theorem invariant (h w t f : Prop) : (leave «rav» h w t (¬f) ∧ leave «shmuel-(amora)» h w t f) ↔ h ∨ w := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold leave at *
  grind

end Talmud.GuestDeparture
