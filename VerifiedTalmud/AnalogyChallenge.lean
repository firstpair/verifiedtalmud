import VerifiedTalmud.Catalog

namespace Talmud.AnalogyChallenge
open Catalog
set_option autoImplicit false

def reply (p : Person) (m l a : Prop) := p=«rabbi-yannai» ∧ ((m → l) ∧ (l → a))

theorem bridge (m l a : Prop) (h : reply «rabbi-yannai» m l a) (x : m) : a ∧ l := by
  unfold reply at *
  grind

theorem independence (m a : Prop) : ((m → True) ∧ ¬reply «rabbi-yannai» m True a) ↔ ¬a := by
  unfold reply at *
  grind

end Talmud.AnalogyChallenge
