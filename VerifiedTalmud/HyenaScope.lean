import VerifiedTalmud.Catalog

namespace Talmud.HyenaScope
open Catalog
set_option autoImplicit false

def addition (p : Person) (h m r : Prop) := p=«rabbi-meir» ∧ (r → h ∧ m)

theorem scope (h m r : Prop) (x : addition «rabbi-meir» h m r) (y : ¬h ∨ ¬m) : ¬r ∧ ¬(addition «rabbi-meir» h m True) := by
  unfold addition at *
  grind

theorem possibility (h m : Prop) : (addition «rabbi-meir» h m True ∧ addition «rabbi-meir» h m False) ↔ h ∧ m := by
  unfold addition at *
  grind

end Talmud.HyenaScope
