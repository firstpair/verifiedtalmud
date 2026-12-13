import VerifiedTalmud.Catalog

namespace Talmud.KoyParentage
open Catalog
set_option autoImplicit false

def parents (p : Person) (a b k : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((k ↔ ¬(a ↔ b)))

theorem swap (a b k : Prop) (x : parents «rabbi-elazar-b-pedat» a b k) : parents «rabbi-elazar-b-pedat» b a k ∧ parents «rabbi-elazar-b-pedat» a (¬b) (¬k) := by
  unfold parents at *
  grind

theorem recover (a k : Prop) : (parents «rabbi-elazar-b-pedat» a True k ↔ ¬(a ↔ k)) ∧ (parents «rabbi-elazar-b-pedat» a False k ↔ (a ↔ k)) := by
  unfold parents at *
  grind

end Talmud.KoyParentage
