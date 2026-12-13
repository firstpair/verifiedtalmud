import VerifiedTalmud.Catalog

namespace Talmud.RetroactiveFood
open Catalog

/- SOURCE: Niddah 6a:7–8.
MODELING: Huna restricts retroactivity to sacrificial food and drink. Within an otherwise eligible interval model ages by elapsed whole hours, with the outer endpoint excluded as a convention. No general retrospective ruling. -/

def included (p : Person) (sacred : Prop) (hours : Nat) := p=«rav-huna» ∧ sacred ∧ hours<24

theorem contrast (h : Nat) : included «rav-huna» True h ∧ ¬included «rav-huna» False h ↔ h≤23 := by
  unfold included at *
  grind

theorem exitCase (h w : Nat) (a : included «rav-huna» True h) : ¬included «rav-huna» True (h+w) ↔ 24-h≤w := by
  unfold included at *
  grind

end Talmud.RetroactiveFood
