import VerifiedTalmud.Catalog

namespace Talmud.WeddingOptions
open Catalog
set_option autoImplicit false

def options (p : Person) (d s a b : Prop) := p=«rabi» ∧ ((d → a) ∧ (s → b) ∧ ¬(d ∧ s))

theorem avoid (d s a b : Prop) (x : options «rabi» d s a b) (q : ¬a ∧ ¬b) : ¬d ∧ ¬s := by
  unfold options at *
  grind

theorem feasible (a b : Prop) : (options «rabi» True False a b ∨ options «rabi» False True a b) ↔ a ∨ b := by
  unfold options at *
  grind

end Talmud.WeddingOptions
