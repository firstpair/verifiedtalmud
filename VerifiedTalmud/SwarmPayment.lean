import VerifiedTalmud.Catalog

namespace Talmud.SwarmPayment
open Catalog
set_option autoImplicit false

/- Distinguish payment for incidental damage from the additional
   permission to cut a branch upon compensation. -/
def option (p : Person) (cut : Prop) (damage branch funds : Nat) :=
  damage ≤ funds ∧ (cut → p = «rabbi-yishmael-b-yohanan-b-berokah» ∧ damage+branch ≤ funds)

theorem difference (cut : Prop) (d b f : Nat) :
    (option «rabbi-yishmael-b-yohanan-b-berokah» cut d b f ∧
    ¬option «rabbi-yohanan-b-berokah» cut d b f) ↔ cut ∧ d+b ≤ f := by
  have h : «rabbi-yohanan-b-berokah» ≠ «rabbi-yishmael-b-yohanan-b-berokah» := by decide
  by_cases hc : cut <;> simp [option,h,hc]
  omega

theorem minimum (d b f : Nat) :
    option «rabbi-yishmael-b-yohanan-b-berokah» True d b f ↔
    (d ≤ f ∧ b ≤ f-d) := by
  simp [option]
  omega

theorem no_buyout (d b f : Nat) :
    ¬option «rabbi-yohanan-b-berokah» True d b f := by
  have h : «rabbi-yohanan-b-berokah» ≠ «rabbi-yishmael-b-yohanan-b-berokah» := by
    decide
  simp [option,h]

end Talmud.SwarmPayment
