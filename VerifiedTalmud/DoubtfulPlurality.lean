import VerifiedTalmud.Catalog

namespace Talmud.DoubtfulPlurality
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 4:7:8.
MODELING: Use Zeira’s report and following clarification on when doubt requires a plurality. Do not infer automatic permission from the loss of that requirement. -/

def needs (p : Person) (count : Nat) := p=«rav-zera» ∧ count≤50

theorem boundary (count : Nat) : needs «rav-zera» count ∧ ¬needs «rav-zera» (count+1) ↔ count=50 := by
  unfold needs at *
  grind

theorem furtherAdditions (count : Nat) (extra : Nat) : needs «rav-zera» count → (¬needs «rav-zera» (count+extra) ↔ 50-count<extra) := by
  unfold needs at *
  grind

end Talmud.DoubtfulPlurality
