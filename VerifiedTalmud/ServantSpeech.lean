import VerifiedTalmud.Catalog

namespace Talmud.ServantSpeech
open Catalog
set_option autoImplicit false

def restriction (p : Person) (w o : Prop) := p=«shimon-bar-yochai» ∧ (¬o ∧ ¬w)

theorem compare (w o : Prop) (x : restriction «shimon-bar-yochai» w o) : ¬(w ∨ o) ∧ ¬restriction «shimon-bar-yochai» True o ∧ ¬restriction «shimon-bar-yochai» w True := by
  unfold restriction at *
  grind

theorem extension (w o : Prop) (h : ¬o) : (¬restriction «shimon-bar-yochai» w o ↔ w) ∧ restriction «shimon-bar-yochai» False o := by
  unfold restriction at *
  grind

end Talmud.ServantSpeech
