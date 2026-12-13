import VerifiedTalmud.Catalog

namespace Talmud.MaternalObjection
open Catalog
set_option autoImplicit false

def relations (p : Person) (s m u : Prop) := p=«rav-chisda» ∧ (s ∧ m ∧ (u → (s ↔ ¬m)))

theorem contrast (s m u : Prop) (x : relations «rav-chisda» s m u) : ¬u ∧ ¬(s → ¬m) := by
  unfold relations at *
  grind

theorem reconcile (u : Prop) : (relations «rav-chisda» True True u ↔ ¬u) ∧ ¬relations «rav-chisda» False True u := by
  unfold relations at *
  grind

end Talmud.MaternalObjection
