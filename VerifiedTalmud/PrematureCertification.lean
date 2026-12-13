import VerifiedTalmud.Catalog

namespace Talmud.PrematureCertification
open Catalog

/- SOURCE: Ketubot 85a:16–17.
MODELING: Model Rava’s apparent-falsehood objection as quoted and subsequently rejected. Times denote writing and identification of signatures by witnesses. -/

def prematureCertification (p : Person) (written : Nat) (seen : Nat) := p=rava ∧ (written<seen)

theorem criterion (written : Nat) (seen : Nat) (d : Nat) : ¬prematureCertification rava (written+d) seen ↔ seen-written≤d := by
  unfold prematureCertification at *
  grind

theorem consequence (written : Nat) (seen : Nat) (second : Nat) : prematureCertification rava written (max seen second) ↔ prematureCertification rava written seen ∨ prematureCertification rava written second := by
  unfold prematureCertification at *
  grind

end Talmud.PrematureCertification
