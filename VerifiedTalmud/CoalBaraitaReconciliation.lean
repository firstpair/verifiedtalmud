import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 134a:8. Two apparently incompatible rulings about sweetening mustard are distributed across metal and wood.
MODEL: Treat wood and metal as disjoint, exhaustive choices only within this comparison. The affirmative ruling excludes wood and the negative excludes metal.
-/
namespace Talmud.CoalBaraitaReconciliation
open Catalog

def test (m w a : Prop) := ¬(m ↔ w) ∧ (m → a) ∧ (w → ¬a)

theorem criterion (m w a n : Prop) (h : test m w a) (q : test m w n) :
    a ↔ n := by
  simp [test] at * <;> grind

theorem boundary (m w x z : Prop) (h : test m w True) (q : test x z False) :
    (m ↔ z) ∧ (w ↔ x) ∧ ¬(m ↔ x) := by
  simp [test] at * <;> grind

end Talmud.CoalBaraitaReconciliation
