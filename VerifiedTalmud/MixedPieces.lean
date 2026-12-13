import VerifiedTalmud.Catalog

namespace Talmud.MixedPieces
open Catalog
set_option autoImplicit false

def mixture (p : Person) (s c o : Prop) := p=«shimon-bar-yochai» ∧ (c ∧ (o ↔ s))

theorem difference (s c o : Prop) (x : mixture «shimon-bar-yochai» s c o) (h : ¬(c ↔ o)) : ¬s ∧ c ∧ ¬o := by
  unfold mixture at *
  grind

theorem diagnose (c o : Prop) : (mixture «shimon-bar-yochai» True c o ∨ mixture «shimon-bar-yochai» False c o) ↔ c := by
  unfold mixture at *
  grind

end Talmud.MixedPieces
