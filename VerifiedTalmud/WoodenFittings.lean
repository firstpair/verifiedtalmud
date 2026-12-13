import VerifiedTalmud.Catalog

namespace Talmud.WoodenFittings
open Catalog
set_option autoImplicit false

def limited (report : Person) (edge sole loop : Prop) :=
  report = «rav» ∧
  ((edge ∧ ¬sole ∧ ¬loop) ∨ (sole ∧ ¬edge ∧ ¬loop) ∨ (loop ∧ ¬edge ∧ ¬sole))

theorem cannot_mix (e s l : Prop) (a : limited «rav» e s l) :
    (e → ¬s ∧ ¬l) ∧ (s → ¬l) := by
  unfold limited at a
  grind

theorem contrast (e s l : Prop)
    (allWood : e ∧ s ∧ l) :
    ¬limited «rav» e s l := by
  unfold limited
  grind

end Talmud.WoodenFittings
