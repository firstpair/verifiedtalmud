import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 103b:9-12. Rav’s inference from Levi’s arrival is defended by two alternative arguments about Rabbi Afes and Rabbi Hanina bar Hama.
MODEL: Condition on the arrival and the two proposed successions. Let Afes dying first be the reported branch and Hanina dying first the alternative. Either Levi’s deference or certainty of the designation excludes the alternative.
-/
namespace Talmud.AcademySuccessionEvidence
open Catalog

def test (v w : Person) (a h d p : Prop) := v=«rabbi-aphes» ∧ w=«rabbi-chanina-b-chama» ∧ ((a ∨ h) ∧ ¬(a ∧ h) ∧ (h → ¬d ∧ ¬p))

theorem criterion (a h d p : Prop) (q : test «rabbi-aphes» «rabbi-chanina-b-chama» a h d p) (k : d ∨ p) :
    a ∧ ¬h := by
  simp [test,«rabbi-aphes»,«rabbi-chanina-b-chama»] at * <;> grind

theorem boundary (d p : Prop) :
    test «rabbi-aphes» «rabbi-chanina-b-chama» True False d p ∧ test «rabbi-aphes» «rabbi-chanina-b-chama» False True d p ↔ ¬d ∧ ¬p := by
  simp [test,«rabbi-aphes»,«rabbi-chanina-b-chama»] at * <;> grind

end Talmud.AcademySuccessionEvidence
