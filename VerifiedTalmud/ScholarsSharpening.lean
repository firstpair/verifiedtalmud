import VerifiedTalmud.Catalog

namespace Talmud.ScholarsSharpening
open Catalog
set_option autoImplicit false

def promise (p : Person) (s t h u m : Prop) := p=«rabbi-elazar-b-pedat» ∧ (((s ∧ t ∧ h) → u ∧ m))

theorem deficit (s t h u m : Prop) (x : promise «rabbi-elazar-b-pedat» s t h u m) (k : s) (l : ¬u ∨ ¬m) : ¬t ∨ ¬h := by
  unfold promise at *
  grind

theorem guards (t h : Prop) : ((promise «rabbi-elazar-b-pedat» True t True False False ↔ ¬t) ∧ (promise «rabbi-elazar-b-pedat» True True h False False ↔ ¬h)) := by
  unfold promise at *
  grind

end Talmud.ScholarsSharpening
