import VerifiedTalmud.Catalog

namespace Talmud.VesselParable
open Catalog
set_option autoImplicit false

def parable (p : Person) (l h o : Prop) := p=«moses» ∧ ((l ∧ h → ¬o) ∧ (¬l ∧ ¬h → o))

theorem contrast (o i : Prop) (a : parable «moses» True True o) (b : parable «moses» False False i) : i ∧ ¬o := by
  unfold parable at *
  grind

theorem limit (l o : Prop) (h : parable «moses» l l o) : (o ↔ ¬l) ∧ ¬(o ↔ l) := by
  unfold parable at *
  grind

end Talmud.VesselParable
