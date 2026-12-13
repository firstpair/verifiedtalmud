import VerifiedTalmud.Catalog

namespace Talmud.ListedExceptions
open Catalog
set_option autoImplicit false

def omission (p : Person) (l e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬l ∧ e

theorem extend (l e m : Prop) (h : omission «rabbi-yochanan-b-napacha» l e) : omission «rabbi-yochanan-b-napacha» (l ∨ m) e ↔ ¬m := by
  unfold omission at *
  grind

theorem two (l m : Prop) (a : omission «rabbi-yochanan-b-napacha» l True) (b : omission «rabbi-yochanan-b-napacha» m True) : omission «rabbi-yochanan-b-napacha» (l ∨ m) True ∧ ¬(¬l → False) := by
  unfold omission at *
  grind

end Talmud.ListedExceptions
