import VerifiedTalmud.Catalog

namespace Talmud.RestingPlace
open Catalog
set_option autoImplicit false

def connected (p : Person) (o a b : Prop) := p=«shimon-bar-yochai» ∧ (o ∧ a ∧ b)

theorem chain (o a b c : Prop) (x : connected «shimon-bar-yochai» o a b) (y : connected «shimon-bar-yochai» o b c) : connected «shimon-bar-yochai» o a c ∧ connected «shimon-bar-yochai» o c a := by
  unfold connected at *
  grind

theorem origin (o a b : Prop) (x : connected «shimon-bar-yochai» o a b) : ¬connected «shimon-bar-yochai» False a b ∧ connected «shimon-bar-yochai» o b a := by
  unfold connected at *
  grind

end Talmud.RestingPlace
