import VerifiedTalmud.Catalog

namespace Talmud.InferiorPortion
open Catalog

/- SOURCE: Temurah 5a:8–9.
MODELING: In the explanation offered for Rava, the sin implied by the text rules out ineffective separation here. No general rule about other prohibitions follows. -/

def account (p : Person) (sin : Prop) (sacred : Prop) (excepted : Prop) := p=rava ∧ ((¬sacred → ¬sin) ∧ (¬excepted → ¬sacred))

theorem criterion (sin : Prop) (sacred : Prop) (excepted : Prop) (h : account rava sin sacred excepted) (s : sin) : sacred ∧ excepted := by
  unfold account at *
  grind

theorem consequence (sin : Prop) (sacred : Prop) (excepted : Prop) (h : ¬excepted) : account rava sin sacred excepted ↔ ¬sin ∧ ¬sacred := by
  unfold account at *
  grind

end Talmud.InferiorPortion
