import VerifiedTalmud.Catalog

namespace Talmud.ClosingOath
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 9:8:5.
MODELING: Represent Simeon’s restriction as necessary only. Transfer the accepted practice concerning Hanan through the text's asserted parallel. Practice denotes acceptance in Hanan's case. -/

def comparison (p : Person) (finalStage : Prop) (oath : Prop) (practice : Prop) (parallelRuling : Prop) := p=«shimon-bar-yochai» ∧ (practice → parallelRuling) ∧ (parallelRuling → oath → finalStage)

theorem noEarlyDemand (finalStage : Prop) (oath : Prop) (practice : Prop) (parallelRuling : Prop) : comparison «shimon-bar-yochai» finalStage oath practice parallelRuling → practice → ¬finalStage → ¬oath := by
  unfold comparison at *
  grind

theorem endLeftOpen (finalStage : Prop) : finalStage → comparison «shimon-bar-yochai» finalStage True True True ∧ comparison «shimon-bar-yochai» finalStage False True True := by
  unfold comparison at *
  grind

end Talmud.ClosingOath
