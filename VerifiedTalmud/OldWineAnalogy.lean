import VerifiedTalmud.Catalog

namespace Talmud.OldWineAnalogy
open Catalog

/- SOURCE: Menachot 87a:6–8.
MODELING: Test the proposed lamb analogy against the baraita attributed here to Rabbi. Restrict to age as the sole issue. Distinguish first choice from retrospective validity. Rava's alternative explanation does not require the lamb analogy. -/

def baraita (p : Person) (older : Prop) (valid : Prop) (preferred : Prop) := p=rabi ∧ (older → ¬preferred ∧ valid)

def fullTransfer (requiredYoung : Prop) (older : Prop) (valid : Prop) := requiredYoung → (older → ¬valid)

def limitedTransfer (requiredYoung : Prop) (older : Prop) (preferred : Prop) := requiredYoung → (older → ¬preferred)

theorem overextension (requiredYoung : Prop) (older : Prop) (valid : Prop) (preferred : Prop) : baraita rabi older valid preferred → (¬fullTransfer requiredYoung older valid ↔ requiredYoung ∧ older) := by
  unfold baraita fullTransfer at *
  grind

theorem consistentRestriction (requiredYoung : Prop) (older : Prop) (valid : Prop) (preferred : Prop) : baraita rabi older valid preferred → older → limitedTransfer requiredYoung older preferred ∧ ¬(valid → preferred) := by
  unfold baraita limitedTransfer at *
  grind

end Talmud.OldWineAnalogy
