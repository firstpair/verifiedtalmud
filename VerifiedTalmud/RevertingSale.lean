import VerifiedTalmud.Catalog

namespace Talmud.RevertingSale
open Catalog

/- SOURCE: Bava Metzia 109a:5–8.
MODELING: Abaye's explanation on Rava's behalf separates the sold asset from enhancement at Jubilee. Use a closed two-party accounting of value, without extrapolating this sale rule to a contractor. -/

def division (p : Person) (land : Nat) (growth : Nat) (owner : Nat) (buyer : Nat) := p=abaye ∧ owner=land ∧ buyer=growth

def allReturns (land : Nat) (growth : Nat) (owner : Nat) (buyer : Nat) := owner=land+growth ∧ buyer=0

theorem rivalAccounting (land : Nat) (growth : Nat) (owner : Nat) (buyer : Nat) : division abaye land growth owner buyer → (allReturns land growth owner buyer ↔ growth=0) := by
  unfold division allReturns at *
  grind

theorem recoveryOfEnhancement (land : Nat) (growth owner buyer l g o b : Nat) : division abaye land growth owner buyer → division abaye l g o b → land+growth=l+g → o<owner → buyer<b ∧ owner-o=b-buyer := by
  unfold division at *
  grind

end Talmud.RevertingSale
