import VerifiedTalmud.Catalog

namespace Talmud.DurableStitches
open Catalog

/- SOURCE: Shabbat 74b:9.
MODELING: Model Rabbi Yohanan's added tying requirement in the two-stitch example. Use two as a minimum count and hold all other requirements fixed. -/

def countOnly (stitches : Nat) := 2≤stitches

def durable (p : Person) (stitches : Nat) (tied : Prop) := p=«rabbi-yochanan-b-napacha» ∧ 2≤stitches ∧ tied

theorem additionalRequirement (stitches : Nat) (tied : Prop) : countOnly stitches ∧ ¬durable «rabbi-yochanan-b-napacha» stitches tied ↔ 2≤stitches ∧ ¬tied := by
  unfold countOnly durable at *
  grind

theorem whenAnotherStitchMatters (stitches : Nat) (tied : Prop) : ¬durable «rabbi-yochanan-b-napacha» stitches tied ∧ durable «rabbi-yochanan-b-napacha» (stitches+1) tied ↔ stitches=1 ∧ tied := by
  unfold durable at *
  grind

end Talmud.DurableStitches
