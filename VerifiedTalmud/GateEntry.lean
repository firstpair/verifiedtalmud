import VerifiedTalmud.Catalog

namespace Talmud.GateEntry
open Catalog
set_option autoImplicit false

def fixes (p : Person) (h c : Prop) := p=«rabbi-yannai» ∧ h ∨ p=«rabbi-yochanan-b-napacha» ∧ (h ∨ c)

theorem difference (h c : Prop) : fixes «rabbi-yochanan-b-napacha» h c ∧ ¬fixes «rabbi-yannai» h c ↔ c ∧ ¬h := by
  have distinct : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold fixes at *
  grind

theorem agree (h c : Prop) : (fixes «rabbi-yochanan-b-napacha» h c ↔ fixes «rabbi-yannai» h c) ↔ (c → h) := by
  have distinct : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold fixes at *
  grind

end Talmud.GateEntry
