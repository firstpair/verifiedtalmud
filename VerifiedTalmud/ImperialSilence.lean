import VerifiedTalmud.Catalog

namespace Talmud.ImperialSilence
open Catalog
set_option autoImplicit false

def account (p : Person) (a c h : Prop) := p=«rav-pappa» ∧ ((a ∨ c) ∧ ¬(a ∧ c) ∧ (a → h) ∧ (c → ¬h))

theorem version (a c h : Prop) (x : account «rav-pappa» a c h) : (h ↔ a) ∧ (c ↔ ¬h) := by
  unfold account at *
  grind

theorem test (a c : Prop) : (account «rav-pappa» a c True ∨ account «rav-pappa» a c False) ↔ (a ↔ ¬c) := by
  unfold account at *
  grind

end Talmud.ImperialSilence
