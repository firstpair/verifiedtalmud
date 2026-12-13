import VerifiedTalmud.Catalog

namespace Talmud.DissolvedBread
open Catalog

/- SOURCE: Pesachim 35a:12–15.
MODELING: Pappa’s proposed link from leaven liability to matza eligibility faces Huna son of Yehoshua’s dissolved-bread objection. Test the proposed restriction to undissolved forms as a hypothetical repair, separate from Idi’s fruit-liquid account. -/

def counter (p : Person) (liable : Prop) (eligible : Prop) (dissolved : Prop) := p=«rav-pappa» ∧ (liable ∧ ¬eligible ∧ ¬dissolved)

theorem criterion (liable : Prop) (eligible : Prop) (dissolved : Prop) : liable ∧ ¬eligible ∧ ¬counter «rav-pappa» liable eligible dissolved ↔ liable ∧ ¬eligible ∧ dissolved := by
  unfold counter at *
  grind

theorem consequence (liable : Prop) (eligible : Prop) (dissolved : Prop) (h : ¬dissolved) : ¬counter «rav-pappa» liable eligible dissolved ↔ (liable → eligible) := by
  unfold counter at *
  grind

end Talmud.DissolvedBread
