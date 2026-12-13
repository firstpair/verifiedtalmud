import VerifiedTalmud.Catalog

namespace Talmud.DewInitiation
open Catalog
set_option autoImplicit false

def mention (p : Person) (r s c : Prop) := p=«rabbi-pedat» ∧ (¬r ∨ s ∨ c)

theorem rain (s c : Prop) : (mention «rabbi-pedat» False s c ∧ ¬mention «rabbi-pedat» True s c) ↔ ¬s ∧ ¬c := by
  unfold mention at *
  grind

theorem proxy (r c : Prop) : (mention «rabbi-pedat» r True c ∧ ¬mention «rabbi-pedat» r False c) ↔ r ∧ ¬c := by
  unfold mention at *
  grind

end Talmud.DewInitiation
