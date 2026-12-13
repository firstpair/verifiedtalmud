import VerifiedTalmud.Catalog

namespace Talmud.RefusalLimits
open Catalog
set_option autoImplicit false

def count (p : Person) (s a b c : Prop) := p=«mar-ukva» ∧ ((s ∧ (a ∨ b ∨ c)) ∨ (¬s ∧ a ∧ b ∧ c))

theorem doubt (a b c : Prop) : (count «mar-ukva» True a b c ∧ ¬count «mar-ukva» False a b c) ↔ (a ∨ b ∨ c) ∧ (¬a ∨ ¬b ∨ ¬c) := by
  unfold count at *
  grind

theorem consensus (a b c : Prop) : (count «mar-ukva» True a b c ↔ count «mar-ukva» False a b c) ↔ ((a ↔ b) ∧ (b ↔ c)) := by
  unfold count at *
  grind

end Talmud.RefusalLimits
