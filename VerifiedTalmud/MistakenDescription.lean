import VerifiedTalmud.Catalog

namespace Talmud.MistakenDescription
open Catalog
set_option autoImplicit false

def possible (p : Person) (initial loss later denial : Prop) :=
  p = «rabbi-yishmael-b-elisha» ∧ (later ↔ initial ∧ ¬loss) ∧ ¬later ∧ denial

theorem both (d : Prop) : (possible «rabbi-yishmael-b-elisha» True True False d ∧
    possible «rabbi-yishmael-b-elisha» False False False d) ↔ d := by
  unfold possible at *
  grind

theorem difference (a loss later d : Prop) (h : possible «rabbi-yishmael-b-elisha» a loss later d) :
    (¬loss → ¬a) ∧ (a → loss) ∧ ¬(¬a ∧ (a ∧ loss)) := by
  unfold possible at *
  grind

end Talmud.MistakenDescription
