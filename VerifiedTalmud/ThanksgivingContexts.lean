import VerifiedTalmud.Catalog

namespace Talmud.ThanksgivingContexts
open Catalog

/- SOURCE: Berakhot 34b:7–11.
MODELING: Rava’s practice with the two contextual answers. Test when his practice avoids both censures. -/

def practice (p : Person) (amidah : Prop) := p=rava ∧ amidah

def censure (hallel : Prop) (meal : Prop) := hallel ∨ meal

theorem consistencyCondition (amidah : Prop) (hallel : Prop) (meal : Prop) : practice rava amidah → (¬censure hallel meal ↔ ¬hallel ∧ ¬meal) := by
  unfold practice censure at *
  grind

theorem secondObjection (amidah : Prop) (hallel : Prop) (meal : Prop) : practice rava amidah → ¬hallel → (practice rava amidah ∧ censure hallel meal ↔ meal) := by
  unfold practice censure at *
  grind

end Talmud.ThanksgivingContexts
