import VerifiedTalmud.Catalog

namespace Talmud.PaymentFallback
open Catalog

/- SOURCE: Bava Kamma 9a:6–8.
MODELING: Huna’s primary means are money or best land. Model the bran fallback only when neither is available. -/

def paymentFallback (p : Person) (cash : Prop) (land : Prop) (bran : Prop) := p=«rav-huna» ∧ (bran ∧ ¬(cash ∨ land))

theorem criterion (cash : Prop) (land : Prop) (bran : Prop) (b : bran) : ¬paymentFallback «rav-huna» cash land bran ↔ cash ∨ land := by
  unfold paymentFallback at *
  grind

theorem consequence (land : Prop) (bran : Prop) : paymentFallback «rav-huna» False land bran ∧ ¬paymentFallback «rav-huna» True land bran ↔ bran ∧ ¬land := by
  unfold paymentFallback at *
  grind

end Talmud.PaymentFallback
