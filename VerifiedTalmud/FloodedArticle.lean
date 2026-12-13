import VerifiedTalmud.Catalog

namespace Talmud.FloodedArticle
open Catalog
set_option autoImplicit false

def available (p : Person) (r _m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬r

theorem recover (r m : Prop) (h : available «rabbi-yochanan-b-napacha» r m) : available «rabbi-yochanan-b-napacha» r (¬m) ∧ ¬available «rabbi-yochanan-b-napacha» (¬r) m := by
  unfold available at *
  grind

theorem refute (r m : Prop) : ¬(available «rabbi-yochanan-b-napacha» r m ↔ ¬m) ↔ ¬(r ↔ m) := by
  unfold available at *
  grind

end Talmud.FloodedArticle
