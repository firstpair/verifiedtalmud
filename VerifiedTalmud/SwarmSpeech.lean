import VerifiedTalmud.Catalog

namespace Talmud.SwarmSpeech
open Catalog
set_option autoImplicit false

def credible (p : Person) (pursuit incidental : Prop) :=
  p = «shmuel-(amora)» ∧ pursuit ∧ incidental

theorem notGeneral (p i : Prop) (h : credible «shmuel-(amora)» p i) :
    ¬credible «shmuel-(amora)» (¬p) i ∧ ¬credible «shmuel-(amora)» p (¬i) := by
  unfold credible at *
  grind

theorem exception (p i marriage rabbinic : Prop) :
    (credible «shmuel-(amora)» p i ∧ ¬marriage ∧ (marriage ∨ rabbinic)) ↔
    p ∧ i ∧ ¬marriage ∧ rabbinic := by
  unfold credible at *
  grind

end Talmud.SwarmSpeech
