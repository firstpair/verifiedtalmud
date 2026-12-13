import VerifiedTalmud.Catalog

namespace Talmud.SongRequirement
open Catalog
set_option autoImplicit false

def required (p : Person) (c l i s : Prop) := p=«rabbi-elazar-b-pedat» ∧ (c ∧ l ∧ i ∧ s)

theorem song (c l i s : Prop) : (required «rabbi-elazar-b-pedat» c l i True ∧ ¬required «rabbi-elazar-b-pedat» c l i s) ↔ c ∧ l ∧ i ∧ ¬s := by
  unfold required at *
  grind

theorem repair (c l i s : Prop) (x : ¬required «rabbi-elazar-b-pedat» c l i s) (a : required «rabbi-elazar-b-pedat» True l i s) : ¬c ∧ s ∧ ¬required «rabbi-elazar-b-pedat» c l i True := by
  unfold required at *
  grind

end Talmud.SongRequirement
