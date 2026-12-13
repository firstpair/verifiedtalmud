import VerifiedTalmud.Catalog

namespace Talmud.LastAwarenessLimit
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 2:1:6.
MODELING: Restrict Yohanan's partial-atonement implication to final awareness without an offering obligation, as in the response. A case outside the restriction is left undecided. -/

def limited (p : Person) (last : Prop) (offering : Prop) (part : Prop) (whole : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (last ∧ ¬offering ∧ part → whole)

def broad (part : Prop) (whole : Prop) := part → whole

theorem counterexampleLocation (last : Prop) (offering : Prop) (part : Prop) (whole : Prop) : limited «rabbi-yochanan-b-napacha» last offering part whole → ¬broad part whole → ¬last ∨ offering := by
  unfold limited broad at *
  grind

theorem bothOutsideAlternatives (part : Prop) (whole : Prop) : part → ¬whole → limited «rabbi-yochanan-b-napacha» False False part whole ∧ limited «rabbi-yochanan-b-napacha» True True part whole ∧ ¬limited «rabbi-yochanan-b-napacha» True False part whole := by
  unfold limited at *
  grind

end Talmud.LastAwarenessLimit
