import VerifiedTalmud.Catalog

namespace Talmud.FigPopulation
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 7:8:1–2.
MODELING: Compare Rav’s seventeen-person division with the literal printed Yohanan wording. Assume a fixed two-meal supply measured in whole fig portions. Test compatibility before any reconciliation. -/

def many (p : Person) (n figs : Nat) := (p=rav ∧ 17≤n) ∨ (p=«rabbi-yochanan-b-napacha» ∧ n≤figs)

theorem cannot (f : Nat) : ¬(¬many «rabbi-yochanan-b-napacha» 16 f ∧ many «rabbi-yochanan-b-napacha» 17 f) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ rav := by decide
  unfold many; grind

theorem gap (f : Nat) : ¬(many rav 16 f ↔ many «rabbi-yochanan-b-napacha» 16 f) ∨ ¬(many rav 17 f ↔ many «rabbi-yochanan-b-napacha» 17 f) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ rav := by decide
  unfold many; grind

end Talmud.FigPopulation
