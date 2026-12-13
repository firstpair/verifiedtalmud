import VerifiedTalmud.Catalog

namespace Talmud.TouchingLoaves
open Catalog
set_option autoImplicit false

def joining (p : Person) (b o t a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((t ↔ b) ∧ (a ↔ o))

theorem opposite (b o t a : Prop) (x : joining «rabbi-yochanan-b-napacha» b o t a) : (¬(t ↔ a) ↔ ¬(b ↔ o)) := by
  unfold joining at *
  grind

theorem rules (b o : Prop) : (joining «rabbi-yochanan-b-napacha» b o True False ∨ joining «rabbi-yochanan-b-napacha» b o False True) ↔ (b ↔ ¬o) := by
  unfold joining at *
  grind

end Talmud.TouchingLoaves
