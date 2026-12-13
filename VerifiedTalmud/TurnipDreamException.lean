import VerifiedTalmud.Catalog

namespace Talmud.TurnipDreamException
open Catalog

/- SOURCE: Berakhot 57b:8.
MODELING: Rav's dream is presented as favorable evidence. Test a blanket exclusion of turnip heads against the proposed distinction for heads still attached. No predictive claim is inferred. -/

def incident (p : Person) (heads : Prop) (favorable : Prop) := p=rav ∧ heads ∧ favorable

def blanket (heads : Prop) (favorable : Prop) := heads → ¬favorable

def restricted (heads : Prop) (attached : Prop) (favorable : Prop) := heads ∧ ¬attached → ¬favorable

theorem resolvingTheObjection (heads : Prop) (attached : Prop) (favorable : Prop) : incident rav heads favorable → (restricted heads attached favorable ↔ attached) := by
  unfold incident restricted at *
  grind

theorem exactRecovery (heads : Prop) (attached : Prop) (favorable : Prop) : restricted heads attached favorable ∧ ¬blanket heads favorable ↔ incident rav heads favorable ∧ attached := by
  unfold incident blanket restricted at *
  grind

end Talmud.TurnipDreamException
