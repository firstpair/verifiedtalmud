import VerifiedTalmud.Catalog

namespace Talmud.WarningCounterexamples
open Catalog

/- SOURCE: Makkot 13b:18.
MODELING: Test Rava's reported two counterexamples to an unrestricted warning requirement. Track obligation consequences abstractly, without supplying any unmentioned procedure. -/

def examples (p : Person) (paschal : Prop) (circumcision : Prop) (warnA : Prop) (warnB : Prop) := p=rava ∧ paschal ∧ circumcision ∧ ¬warnA ∧ ¬warnB

def claim (paschal : Prop) (circumcision : Prop) (warnA : Prop) (warnB : Prop) := (paschal → warnA) ∧ (circumcision → warnB)

theorem bothInstancesIndependentlyRefute (paschal : Prop) (circumcision : Prop) (warnA : Prop) (warnB : Prop) : examples rava paschal circumcision warnA warnB → ¬((paschal → warnA) ∨ (circumcision → warnB)) := by
  unfold examples at *
  grind

theorem oneCorrectionInsufficient (paschal : Prop) (circumcision : Prop) (warnA : Prop) (warnB : Prop) : examples rava paschal circumcision warnA warnB → ¬claim paschal circumcision True warnB ∧ ¬claim paschal circumcision warnA True := by
  unfold examples claim at *
  grind

end Talmud.WarningCounterexamples
