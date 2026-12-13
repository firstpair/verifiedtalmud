import VerifiedTalmud.Catalog

namespace Talmud.DismissalEves
open Catalog
set_option autoImplicit false

def dismiss (p : Person) (a k y : Prop) := (p=«rabban-yochanan-b-zakkai» ∨ p=«rabbi-eliezer-b-hyrcanus») ∧ (a → k ∨ y)

theorem ordinary (a k y : Prop) (x : dismiss «rabban-yochanan-b-zakkai» a k y) (z : ¬k) (w : ¬y) : ¬a := by
  have distinct : «rabban-yochanan-b-zakkai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold dismiss at *
  grind

theorem both (a b k y : Prop) (x : dismiss «rabban-yochanan-b-zakkai» a k y) (z : dismiss «rabbi-eliezer-b-hyrcanus» b k y) (w : a ∨ b) (u : ¬k) : y := by
  have distinct : «rabban-yochanan-b-zakkai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold dismiss at *
  grind

end Talmud.DismissalEves
