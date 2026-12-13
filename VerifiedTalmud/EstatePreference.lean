import VerifiedTalmud.Catalog

namespace Talmud.EstatePreference
open Catalog
set_option autoImplicit false

def objection (p : Person) (constitutive : Prop) (death writing : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ constitutive ∧ death < writing

theorem distinction (d w : Nat) :
    objection «rabbi-yochanan-b-napacha» True d w ∧ ¬objection «rabbi-yochanan-b-napacha» False d w ↔ d < w := by
  simp [objection]

theorem postponement (c : Prop) (d w lag : Nat) :
    ¬objection «rabbi-yochanan-b-napacha» c d w ∧ objection «rabbi-yochanan-b-napacha» c d (w+lag) ↔
      c ∧ w ≤ d ∧ d-w < lag := by
  unfold objection
  grind

end Talmud.EstatePreference
