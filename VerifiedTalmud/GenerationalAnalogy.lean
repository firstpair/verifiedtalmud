import VerifiedTalmud.Catalog

namespace Talmud.GenerationalAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 5:1:6.
MODELING: Abba bar Zemina transmits Zeira’s two analogies. Use ranks zero donkey, one human, two angel. These are the stated alternatives, before Mana’s further comment. -/

def comparison (p : Person) (earlier : Nat) (later : Nat) := p=«rav-zera» ∧ ((earlier=2 ∧ later=1) ∨ (earlier=1 ∧ later=0))

theorem uniformDrop (earlier : Nat) (later : Nat) : comparison «rav-zera» earlier later ↔ earlier=later+1 ∧ earlier≤2 := by
  unfold comparison at *
  grind

theorem noReversal (earlier : Nat) (later : Nat) : comparison «rav-zera» earlier later → ¬comparison «rav-zera» later earlier := by
  unfold comparison at *
  grind

end Talmud.GenerationalAnalogy
