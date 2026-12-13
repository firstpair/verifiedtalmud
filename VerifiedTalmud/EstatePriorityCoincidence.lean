import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 84a:12. Rabbi Tarfon favors the disadvantaged claimant while Rabbi Akiva awards the property to the heirs.
MODEL: Assume one claimant class singled out as disadvantaged. The second flag records an award to heirs, collapsing the wife and creditor into one alternative.
-/
namespace Talmud.EstatePriorityCoincidence
open Catalog

def test (v : Person) (d h : Prop) := v=«rabbi-tarfon» ∧ (d ↔ h) ∨ v=«rabbi-akiva» ∧ h

theorem criterion (d h : Prop) :
    test «rabbi-tarfon» d h ∧ test «rabbi-akiva» d h ↔ d ∧ h := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

theorem boundary (d h : Prop) (q : test «rabbi-tarfon» d h) :
    test «rabbi-akiva» d (¬h) ↔ ¬d := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

end Talmud.EstatePriorityCoincidence
