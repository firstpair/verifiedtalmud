import VerifiedTalmud.Catalog

namespace Talmud.VigilantBaking
open Catalog
set_option autoImplicit false

def explain (p : Person) (b k : Prop) := p=«rav-ashi» ∧ b ∧ ¬k

theorem equal (b k : Prop) (h : explain «rav-ashi» b k) : ¬(b ↔ k) ∧ ¬(b → k) := by
  unfold explain at *
  grind

theorem contradiction (b k : Prop) (h : b → k) : ¬explain «rav-ashi» b k ∧ (¬k → ¬b) := by
  unfold explain at *
  grind

end Talmud.VigilantBaking
