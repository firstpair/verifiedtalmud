import VerifiedTalmud.Catalog

namespace Talmud.MultipleFifthTextsInterpretation
open Catalog

/- SOURCE: Arakhin 14b:18.
MODELING: Use the baraita agreeing with Rava on the purchased field verdict by valuation analogy. The baraita's reason is kept distinct from Rava's. Let fee be the hypothetical fifth. -/

def assessment (p : Person) (principal : Nat) (paid : Nat) := p=rava ∧ paid=principal

def alternative (principal : Nat) (fee : Nat) (paid : Nat) := paid=principal+fee

theorem commonAmount (principal : Nat) (fee : Nat) (paid : Nat) : assessment rava principal paid → (alternative principal fee paid ↔ fee=0) := by
  unfold assessment alternative at *
  grind

theorem twoRedemptions (principal : Nat) (fee : Nat) (paid : Nat) : assessment rava principal paid → ∀ n k f : Nat, assessment rava n k → (paid+k<principal+fee+n+f ↔ 0<fee ∨ 0<f) := by
  unfold assessment at *
  grind

end Talmud.MultipleFifthTextsInterpretation
