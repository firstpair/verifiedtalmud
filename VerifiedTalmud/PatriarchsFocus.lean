import VerifiedTalmud.Catalog

namespace Talmud.PatriarchsFocus
open Catalog

/- SOURCE: Berakhot 34b:15–16.
MODELING: Safra’s alternative transmission. Interpret full attention as including the first blessing and distinguish inability from failure. -/

def adequate (p : Person) (able : Prop) (allBlessings : Prop) (first : Prop) := p=«rav-safra» ∧ ((able ∧ allBlessings) ∨ (¬able ∧ first))

theorem necessaryFocus (able : Prop) (allBlessings : Prop) (first : Prop) : adequate «rav-safra» able allBlessings first → (allBlessings → first) → first := by
  unfold adequate at *
  grind

theorem fallbackGap (able : Prop) (allBlessings : Prop) (first : Prop) : first → ¬allBlessings → (adequate «rav-safra» able allBlessings first ↔ ¬able) := by
  unfold adequate at *
  grind

end Talmud.PatriarchsFocus
