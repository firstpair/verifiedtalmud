import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 50a:10. Two reports of Rav Ketina’s observation about schooling under six are reconciled together or by physical condition.
MODEL: Compare the joint reading with one assigning weakness to a frail child and learning advantage to a healthy child. Let b mean robust health and p and q the two reported effects.
-/
namespace Talmud.EarlySchoolDualReadings
open Catalog

def test (v : Person) (r b p q : Prop) := v=«rav-ketina» ∧ ((r ∧ p ∧ q) ∨ (¬r ∧ (p ↔ ¬b) ∧ (q ↔ b)))

theorem criterion (b p q : Prop) (h : test «rav-ketina» False b p q) :
    (p ↔ ¬q) ∧ ¬test «rav-ketina» True b p q := by
  simp [test] at * <;> grind

theorem boundary (b p q : Prop) :
    test «rav-ketina» False b p q ∧ test «rav-ketina» False (¬b) q p ↔ (p ↔ ¬b) ∧ (q ↔ b) := by
  simp [test] at * <;> grind

end Talmud.EarlySchoolDualReadings
