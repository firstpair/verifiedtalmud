import VerifiedTalmud.Catalog

namespace Talmud.VowSubstitute
open Catalog
set_option autoImplicit false

def substitution (p : Person) (m e b : Prop) := p=«rava» ∧ ((m → ¬b) ∧ (e → ¬b))

theorem incompatibility (m e b : Prop) (h : substitution «rava» m e b) (x : m ∨ e) : ¬b ∧ ¬((m ∨ e) → b) := by
  unfold substitution at *
  grind

theorem comparison (m e : Prop) : (substitution «rava» m e True ↔ ¬m ∧ ¬e) ∧ substitution «rava» m e False := by
  unfold substitution at *
  grind

end Talmud.VowSubstitute
