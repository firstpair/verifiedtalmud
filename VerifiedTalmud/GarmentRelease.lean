import VerifiedTalmud.Catalog

namespace Talmud.GarmentRelease
open Catalog

/- SOURCE: Bava Kamma 27a:8–9.
MODELING: Model Rava's garment precedent within the authorized damage cases. Distinguish bare instruction from a release attached to it. -/

def ruling (p : Person) (instructed : Prop) (waiver : Prop) (liable : Prop) := p=rava ∧ (instructed → (liable ↔ ¬waiver))

def consentDefense (instructed : Prop) (liable : Prop) := instructed → ¬liable

theorem decisiveException (instructed : Prop) (waiver : Prop) (liable : Prop) : ruling rava instructed waiver liable → (¬consentDefense instructed liable ↔ instructed ∧ ¬waiver) := by
  unfold ruling consentDefense at *
  grind

theorem changedCondition (instructed : Prop) (waiver : Prop) (liable : Prop) : instructed → ruling rava instructed waiver liable → ruling rava instructed (¬waiver) (¬liable) ∧ ¬ruling rava instructed (¬waiver) liable := by
  unfold ruling at *
  grind

end Talmud.GarmentRelease
