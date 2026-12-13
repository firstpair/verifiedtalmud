import VerifiedTalmud.Catalog

namespace Talmud.RemarriageLiteralSense
open Catalog

/- SOURCE: Yevamot 11b:7–10.
MODELING: In the first formulation of Rav Yehuda's question, original denotes applying defilement directly to remarriage and retained preserving that result alongside another interpretation. Model only this ground of extension to the co-wife. -/

def question (p : Person) (original : Prop) (retained : Prop) (coWife : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (coWife ↔ original ∨ retained)

theorem noEffectUnderDirectReading (original : Prop) (retained : Prop) (coWife : Prop) : question «rav-yehudah-b-yechezkel» original retained coWife → original → coWife ∧ question «rav-yehudah-b-yechezkel» original False coWife := by
  unfold question at *
  grind

theorem liveDilemma (original : Prop) (retained : Prop) (coWife : Prop) : ¬original → question «rav-yehudah-b-yechezkel» original retained coWife → ¬question «rav-yehudah-b-yechezkel» original (¬retained) coWife := by
  unfold question at *
  grind

end Talmud.RemarriageLiteralSense
