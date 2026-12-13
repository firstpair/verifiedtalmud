import VerifiedTalmud.Catalog

namespace Talmud.WaterAndDetachment
open Catalog

/- SOURCE: Avodah Zarah 59a:1–4.
MODELING: Compare Yohanan's contrast for public water with proposed exemptions for connected objects and objects separated without human action. Model these exemptions conditionally, not as settled. -/

def rule (p : Person) (publicWater : Prop) (forbidden : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (publicWater → ¬forbidden)

def attached (connected : Prop) (forbidden : Prop) := connected → ¬forbidden

def wave (natural : Prop) (forbidden : Prop) := natural → ¬forbidden

theorem privateExampleNeedsMore (publicWater : Prop) (connected : Prop) (natural : Prop) (forbidden : Prop) : rule «rabbi-yochanan-b-napacha» publicWater forbidden → attached connected forbidden → wave natural forbidden → forbidden → ¬publicWater ∧ ¬connected ∧ ¬natural := by
  unfold rule attached wave at *
  grind

theorem separatingTheIssue (connected : Prop) (natural : Prop) : ¬connected → ¬natural → attached connected True ∧ wave natural True ∧ rule «rabbi-yochanan-b-napacha» False True ∧ ¬rule «rabbi-yochanan-b-napacha» True True := by
  unfold rule attached wave at *
  grind

end Talmud.WaterAndDetachment
