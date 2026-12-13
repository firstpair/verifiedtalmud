import VerifiedTalmud.Catalog

namespace Talmud.GrowthOrLoss
open Catalog

/- SOURCE: Bava Metzia 109a:9–11.
MODELING: Separate Pappa's initial anticipation argument from the alternative explanation by loss. Compare possible grounds for requesting compensation, without deciding its amount or the final rebuttal. -/

def expectation (p : Person) (anticipated : Prop) (claim : Prop) := p=«rav-pappa» ∧ (claim → anticipated)

def damage (loss : Prop) (claim : Prop) := claim → loss

theorem distinguishingGrounds (anticipated : Prop) (loss : Prop) (claim : Prop) : ¬(expectation «rav-pappa» anticipated claim ↔ damage loss claim) ↔ claim ∧ ¬(anticipated ↔ loss) := by
  unfold expectation damage at *
  grind

theorem unanticipatedGrowth (anticipated : Prop) (loss : Prop) (claim : Prop) : damage loss claim ∧ ¬expectation «rav-pappa» anticipated claim ↔ claim ∧ loss ∧ ¬anticipated := by
  unfold expectation damage at *
  grind

end Talmud.GrowthOrLoss
