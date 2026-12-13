import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:5:3. The report in Zeira’s name permits oil on the head subject to two route exclusions.
MODEL: Test only the quoted route restriction, leaving the competing accounts of cotton wool unresolved.
-/
namespace Talmud.EarTreatmentRoute
open Catalog

def test (v : Person) (h d k : Prop) := v=«rav-zera» ∧ (h ∧ ¬d ∧ ¬k)

theorem criterion (h d k : Prop) :
    test «rav-zera» h d k ↔ test «rav-zera» h d False ∧ test «rav-zera» h False k := by
  simp [test] at * <;> grind

theorem boundary (h d k : Prop) :
    test «rav-zera» h d False ∧ ¬test «rav-zera» h d k ↔ h ∧ ¬d ∧ k := by
  simp [test] at * <;> grind

end Talmud.EarTreatmentRoute
