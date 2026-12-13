import VerifiedTalmud.Catalog

namespace Talmud.FragileWidth
open Catalog
set_option autoImplicit false

def beam (p : Person) (w s a b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((a ↔ w) ∧ (b ↔ w ∧ s))

theorem gap (w s a b : Prop) (x : beam «rabbi-yehudah-b-ilai» w s a b) : (a ∧ ¬b ↔ w ∧ ¬s) ∧ (b → a) := by
  unfold beam at *
  grind

theorem repair (w s a b : Prop) (x : beam «rabbi-yehudah-b-ilai» w s a b) : beam «rabbi-yehudah-b-ilai» w True a a ∧ (¬w → ¬a ∧ ¬b) := by
  unfold beam at *
  grind

end Talmud.FragileWidth
