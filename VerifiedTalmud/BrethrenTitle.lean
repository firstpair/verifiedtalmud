import VerifiedTalmud.Catalog

namespace Talmud.BrethrenTitle
open Catalog
set_option autoImplicit false

def address (p : Person) (l b m : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((l → b ∧ ¬m) ∧ (¬l → m ∧ ¬b))

theorem exclusive (l b m : Prop) (h : address «rabbi-elazar-b-pedat» l b m) : (b ↔ ¬m) ∧ (b ↔ l) := by
  unfold address at *
  grind

theorem switch (l b m j k : Prop) (x : address «rabbi-elazar-b-pedat» l b m) (h : address «rabbi-elazar-b-pedat» (¬l) j k) : (j ↔ m) ∧ (k ↔ b) := by
  unfold address at *
  grind

end Talmud.BrethrenTitle
