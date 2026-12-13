import VerifiedTalmud.Catalog

namespace Talmud.FourRows
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 3:3:5.
MODELING: Assume Lakish’s four rows in an open field. Outer means treating both outside rows as beds. Inner denotes Zeira’s three within six qualification, without specifying its contested geometry. -/

def first (p : Person) (outer : Prop) := p=«rabbi-yochanan-b-napacha» ∧ outer

def second (p : Person) (inner : Prop) := p=«rav-zera» ∧ inner

theorem combinedLimit (outer : Prop) (inner : Prop) : first «rabbi-yochanan-b-napacha» outer ∧ ¬(first «rabbi-yochanan-b-napacha» outer ∧ second «rav-zera» inner) ↔ outer ∧ ¬inner := by
  unfold first second at *
  grind

theorem independentReadings (outer : Prop) (inner : Prop) : ¬(first «rabbi-yochanan-b-napacha» outer ↔ second «rav-zera» inner) ↔ (outer ∨ inner) ∧ ¬(outer ∧ inner) := by
  unfold first second at *
  grind

end Talmud.FourRows
