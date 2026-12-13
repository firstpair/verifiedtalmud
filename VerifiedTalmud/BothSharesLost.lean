import VerifiedTalmud.Catalog

namespace Talmud.BothSharesLost
open Catalog

/- SOURCE: Kiddushin 70a:8–9.
MODELING: Model the homily reported in Rav's name concerning marriage for money. Count the two positive shares separately, with the entire loss within them. -/

def account (p : Person) (his : Nat) (hers : Nat) (lost : Nat) (remaining : Nat) := p=rav ∧ 0<his ∧ 0<hers ∧ lost+remaining=his+hers ∧ remaining=0

theorem oneShareInsufficient (his : Nat) (hers : Nat) (lost : Nat) (remaining : Nat) : account rav his hers lost remaining → his<lost ∧ hers<lost := by
  unfold account at *
  grind

theorem relativeShare (his : Nat) (hers : Nat) (lost : Nat) (remaining : Nat) : account rav his hers lost remaining → (lost<2*his ↔ hers<his) := by
  unfold account at *
  grind

end Talmud.BothSharesLost
