import VerifiedTalmud.Catalog

namespace Talmud.DoubleErrorQuestion
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 7:1:12.
MODELING: Take Zeira's objection as preserving the per-work count when error about the day is added. Compare the single-count answer for positive numbers of distinct works. -/

def objection (p : Person) (kinds : Nat) (total : Nat) := p=«rav-zera» ∧ 0<kinds ∧ total=kinds

def single (kinds : Nat) (total : Nat) := 0<kinds ∧ total=1

theorem concordance (kinds : Nat) (total : Nat) : objection «rav-zera» kinds total ∧ single kinds total ↔ kinds=1 ∧ total=1 := by
  unfold objection single at *
  grind

theorem excess (kinds : Nat) (total : Nat) : objection «rav-zera» kinds total → ¬single kinds total → 0<total-1 ∧ (total-1)+1=kinds := by
  unfold objection single at *
  grind

end Talmud.DoubleErrorQuestion
