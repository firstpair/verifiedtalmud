import VerifiedTalmud.Catalog

namespace Talmud.FourthTransfer
open Catalog

/- SOURCE: Sotah 29b:9–11.
MODELING: Formalize Yose’s a fortiori inference conditionally. The benchmark lacks atonement. Transfer to a third-degree item is a premise for this comparison only. -/

def inference (p : Person) (benchmark : Prop) (third : Prop) (stronger : Prop) (fourth : Prop) := p=«rabbi-yose-b-chalafta» ∧ (benchmark ∧ third ∧ (benchmark → third → stronger → fourth))

theorem criterion (benchmark : Prop) (third : Prop) (stronger : Prop) (fourth : Prop) (h : inference «rabbi-yose-b-chalafta» benchmark third stronger fourth) (c : stronger) : fourth := by
  unfold inference at *
  grind

theorem consequence (benchmark : Prop) (third : Prop) (stronger : Prop) : inference «rabbi-yose-b-chalafta» benchmark third stronger False ↔ benchmark ∧ third ∧ ¬stronger := by
  unfold inference at *
  grind

end Talmud.FourthTransfer
