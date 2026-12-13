import VerifiedTalmud.Catalog

namespace Talmud.ThreeHarvests
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 3:6:1–3.
MODELING: In Zeira’s three-year evidence problem test whether three brothers and one common witness can supply three pairs. Count annual pair-slots, not distinct people. Do not infer a general rule on disqualification. -/

def supplied (p : Person) (brothers : Nat) (common : Nat) := p=«rav-zera» ∧ (3≤brothers ∧ 3≤common)

theorem criterion (brothers : Nat) (common : Nat) (h : brothers+common=6) : supplied «rav-zera» brothers common ↔ brothers=common := by
  unfold supplied at *
  grind

theorem consequence (brothers : Nat) (common : Nat) (h : brothers=3 ∧ common≤3) : supplied «rav-zera» brothers common ↔ common=3 := by
  unfold supplied at *
  grind

end Talmud.ThreeHarvests
