import VerifiedTalmud.Catalog

namespace Talmud.WorkshopConsent
open Catalog

/- SOURCE: Bava Kamma 32b:7–9.
MODELING: Model Yose bar Hanina’s distinction of private entry and Rava’s objection from stronger consent as competing readings. Consequence denotes the disputed exile ruling only. -/

def distinction (p : Person) (consequence : Prop) := p=«rabbi-yose-b-chanina» ∧ ¬consequence

def comparison (p : Person) (publicCase : Prop) (consent : Prop) (consequence : Prop) := p=rava ∧ (publicCase ∧ consent → consequence)

theorem conflictPremises (publicCase : Prop) (consent : Prop) (consequence : Prop) : comparison rava publicCase consent consequence → publicCase → distinction «rabbi-yose-b-chanina» consequence → ¬consent := by
  unfold distinction comparison at *
  grind

theorem costOfDistinction (publicCase : Prop) (consent : Prop) (consequence : Prop) : consent → (distinction «rabbi-yose-b-chanina» consequence ∧ comparison rava publicCase consent consequence ↔ ¬publicCase ∧ ¬consequence) := by
  unfold distinction comparison at *
  grind

end Talmud.WorkshopConsent
