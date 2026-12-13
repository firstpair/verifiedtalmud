import VerifiedTalmud.Catalog

namespace Talmud.WaitingThirds
open Catalog

/- SOURCE: Bava Kamma 112b:9–11.
MODELING: Start after the preliminary appearances. Count elapsed days without payment, distinguishing express refusal from a promise. Ignore later qualifications concerning the debt. -/

def ready (p : Person) (refuses : Prop) (days : Nat) := p=rava ∧ (refuses ∨ days≥90)

theorem lastPeriod (n : Nat) : ready rava False (30+30+n) ↔ n≥30 := by
  unfold ready at *
  grind

theorem gap (n : Nat) : ready rava True n ∧ ¬ready rava False n ↔ n<90 := by
  unfold ready at *
  grind

end Talmud.WaitingThirds
