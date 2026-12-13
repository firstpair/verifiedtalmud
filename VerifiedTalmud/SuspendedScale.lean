import VerifiedTalmud.Catalog

namespace Talmud.SuspendedScale
open Catalog
set_option autoImplicit false

def scale (p : Person) (f m b : Prop) := p=«shmuel-(amora)» ∧ ((b ↔ f) ∧ m)

theorem condition (f m b : Prop) (x : scale «shmuel-(amora)» f m b) : (m ∧ ¬b ↔ ¬f) ∧ (b → f) := by
  unfold scale at *
  grind

theorem change (f m b : Prop) (x : scale «shmuel-(amora)» f m b) : scale «shmuel-(amora)» (¬f) m (¬b) ∧ ¬scale «shmuel-(amora)» (¬f) m b := by
  unfold scale at *
  grind

end Talmud.SuspendedScale
