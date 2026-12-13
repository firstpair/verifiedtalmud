import VerifiedTalmud.Catalog

namespace Talmud.PledgeCompletion
open Catalog
set_option autoImplicit false

def pledge (p : Person) (o v : Prop) := p=«rava» ∧ (o ∧ ¬v)

theorem opening (o v : Prop) (x : pledge «rava» o v) : o ∧ ¬(o → v) := by
  unfold pledge at *
  grind

theorem diverge (o v : Prop) : pledge «rava» o v ↔ (o ∧ ¬(o ∧ v)) := by
  unfold pledge at *
  grind

end Talmud.PledgeCompletion
