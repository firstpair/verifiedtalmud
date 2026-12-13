import VerifiedTalmud.Catalog

namespace Talmud.ChallahExpansion
open Catalog
set_option autoImplicit false

def extension (p : Person) (w b o : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (w ∨ b ∨ o)

theorem extra (w b o : Prop) : (extension «rabbi-yishmael-b-elisha» w b o ∧ ¬(w ∨ b)) ↔ o ∧ ¬w ∧ ¬b := by
  unfold extension at *
  grind

theorem limit (w b o : Prop) (x : extension «rabbi-yishmael-b-elisha» w b o) (a : ¬o) (h : ¬w) : b ∧ ¬ extension «rabbi-yishmael-b-elisha» w False o := by
  unfold extension at *
  grind

end Talmud.ChallahExpansion
