import VerifiedTalmud.Catalog

namespace Talmud.PublicAltars
open Catalog
set_option autoImplicit false

def offer (p : Person) (l v t : Prop) := p=«shimon-bar-yochai» ∧ (v ∨ l ∧ t)

theorem difference (v t : Prop) : (offer «shimon-bar-yochai» True v t ∧ ¬offer «shimon-bar-yochai» False v t) ↔ ¬v ∧ t := by
  unfold offer at *
  grind

theorem neither (v t : Prop) : (¬offer «shimon-bar-yochai» True v t ∧ ¬offer «shimon-bar-yochai» False v t) ↔ ¬v ∧ ¬t := by
  unfold offer at *
  grind

end Talmud.PublicAltars
