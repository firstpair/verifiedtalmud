import VerifiedTalmud.Catalog

namespace Talmud.FruitAuthorization
open Catalog

/- SOURCE: Gittin 65b:4–8.
MODELING: Fix actual substitution of dates and figs. Contrast Rabba’s explanation by insistence with Yosef’s explanation by ownership as given in the translation. -/

def insistence (p : Person) (particular : Prop) (valid : Prop) := p=«rabbah-b-nachmani» ∧ (valid ↔ ¬particular)

def ownership (p : Person) (own : Prop) (valid : Prop) := p=«rav-yosef-b-chiyya» ∧ (valid ↔ own)

theorem reconciliation (own : Prop) (particular : Prop) (valid : Prop) : insistence «rabbah-b-nachmani» particular valid → (ownership «rav-yosef-b-chiyya» own valid ↔ (own ↔ ¬particular)) := by
  unfold insistence ownership at *
  grind

theorem separatingExample (own : Prop) (particular : Prop) (valid : Prop) : own → particular → ¬(insistence «rabbah-b-nachmani» particular valid ↔ ownership «rav-yosef-b-chiyya» own valid) := by
  unfold insistence ownership at *
  grind

end Talmud.FruitAuthorization
