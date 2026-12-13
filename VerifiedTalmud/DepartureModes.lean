import VerifiedTalmud.Catalog

namespace Talmud.DepartureModes
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:5:1–2.
MODELING: Compare repudiation with divorce for a particular earlier union. Yohanan reports Yannai’s caution about aspersion. Treat that concern as distinct from a court bar arising from the repudiation itself. -/

def departureModes (p : Person) (refusal : Prop) (mayReturn : Prop) (concern : Prop) (courtBar : Prop) := p=«rabbi-yannai» ∧ ((mayReturn ↔ refusal) ∧ (refusal → ¬courtBar) ∧ (concern → refusal))

theorem criterion (refusal : Prop) (mayReturn : Prop) (concern : Prop) (courtBar : Prop) (h : departureModes «rabbi-yannai» refusal mayReturn concern courtBar) (c : concern) : mayReturn ∧ ¬courtBar := by
  unfold departureModes at *
  grind

theorem consequence : departureModes «rabbi-yannai» True True True False ∧ departureModes «rabbi-yannai» True True False False := by
  unfold departureModes at *
  grind

end Talmud.DepartureModes
