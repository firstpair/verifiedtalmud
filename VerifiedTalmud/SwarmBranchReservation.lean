import VerifiedTalmud.Catalog

namespace Talmud.SwarmBranchReservation
open Catalog
set_option autoImplicit false

def mayAct (p : Person) (b c : Prop) := (p=«rabbi-yohanan-b-berokah» ∧ ¬b) ∨ (p=«rabbi-yishmael-b-yohanan-b-berokah» ∧ (¬b ∨ c))

theorem inclusion (b c : Prop) (h : mayAct «rabbi-yohanan-b-berokah» b c) : mayAct «rabbi-yishmael-b-yohanan-b-berokah» b c ∧ ¬b := by
  have distinct : «rabbi-yishmael-b-yohanan-b-berokah» ≠ «rabbi-yohanan-b-berokah» := by decide
  unfold mayAct at *
  grind

theorem gap (b c : Prop) : (mayAct «rabbi-yishmael-b-yohanan-b-berokah» b c ∧ ¬mayAct «rabbi-yohanan-b-berokah» b c) ↔ b ∧ c := by
  have distinct : «rabbi-yishmael-b-yohanan-b-berokah» ≠ «rabbi-yohanan-b-berokah» := by decide
  unfold mayAct at *
  grind

end Talmud.SwarmBranchReservation
