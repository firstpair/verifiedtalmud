import VerifiedTalmud.Catalog

namespace Talmud.SukkahAnalogyGap
open Catalog
set_option autoImplicit false

def routes (p : Person) (t f l v s : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (((t ∨ f) → s) ∧ (v → l → s))

theorem remaining_route (t f l v s : Prop) (x : routes «rabbi-eliezer-b-hyrcanus» t f l v s) (h : ¬t ∧ ¬f) (y : v ∧ l) : s ∧ ¬(t ∨ f) := by
  unfold routes at *
  grind

theorem independent (l v : Prop) : (routes «rabbi-eliezer-b-hyrcanus» False False l v False) ↔ (¬l ∨ ¬v) := by
  unfold routes at *
  grind

end Talmud.SukkahAnalogyGap
