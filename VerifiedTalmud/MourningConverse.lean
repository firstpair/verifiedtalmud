import VerifiedTalmud.Catalog

namespace Talmud.MourningConverse
open Catalog
set_option autoImplicit false

def support (p : Person) (f m : Prop) := p=«rav-ashi» ∧ (f → m)

theorem choice (m : Prop) : support «rav-ashi» True m ∧ support «rav-ashi» False m ↔ m := by
  unfold support at *
  grind

theorem gap (f m : Prop) : support «rav-ashi» f m ∧ ¬(¬f → ¬m) ↔ ¬f ∧ m := by
  unfold support at *
  grind

end Talmud.MourningConverse
