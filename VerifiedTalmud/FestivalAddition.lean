import VerifiedTalmud.Catalog

namespace Talmud.FestivalAddition
open Catalog
set_option autoImplicit false

def credit (p : Person) (e d a o : Prop) := p=«shimon-bar-yochai» ∧ ((e ∧ d → a ∧ o))

theorem missing (e d a o : Prop) (x : credit «shimon-bar-yochai» e d a o) (y : ¬a ∨ ¬o) : ¬e ∨ ¬d := by
  unfold credit at *
  grind

theorem insufficient (e d : Prop) (y : ¬d) : credit «shimon-bar-yochai» e d False False ∧ credit «shimon-bar-yochai» e d True True := by
  unfold credit at *
  grind

end Talmud.FestivalAddition
