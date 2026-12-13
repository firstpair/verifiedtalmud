import VerifiedTalmud.Catalog

namespace Talmud.DistinctDamages
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 4:7:2.
MODELING: Model only the two monetary categories, damages and ransom. Compare the report followed by Zeira with the alternative attributed to Yannai. Use separate parameters for the transmitter’s reading and the legal position being reported. -/

def due (reporter view : Person) (ransom : Prop) :=
  view = «rabbi-meir» ∨ (reporter = «rav-zera» ∧ ransom)

theorem reports (p : Person) (r : Prop) :
    (due «rav-zera» p r ∧ ¬due «rabbi-yannai» p r) ↔ r ∧ p ≠ «rabbi-meir» := by
  have h : «rabbi-yannai» ≠ «rav-zera» := by decide
  unfold due
  grind

theorem diagnostic (p : Person) :
    (due p «rabbi-meir» True ↔ due p «rabbi-yehudah-b-ilai» True) ↔ p = «rav-zera» := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [due,h]

theorem damagesAlone :
    ¬∃ f : Prop → Prop, ∀ p, f (due p «rabbi-yehudah-b-ilai» False) ↔
      due p «rabbi-yehudah-b-ilai» True := by
  rintro ⟨f,h⟩
  have a := h «rav-zera»
  have b := h «rabbi-yannai»
  have k : «rabbi-yannai» ≠ «rav-zera» := by decide
  have j : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [due,k,j] at a b
  contradiction

end Talmud.DistinctDamages
