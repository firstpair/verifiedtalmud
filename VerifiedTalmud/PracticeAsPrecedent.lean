import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 30b:4. Rabbi Zeira infers a broader reading of the Mishnah from Rav Yitzhak bar Shmuel bar Marta’s conduct.
MODEL: Treat the observed purchase as evidence of acceptance only if deliberate and the disputed fact was known. Test the additional assumption that the favored reading is needed to explain acceptance, leaving independent reasons open.
-/
namespace Talmud.PracticeAsPrecedent
open Catalog

def test (v w : Person) (d k r a : Prop) := v=«rav-zera» ∧ w=«rav-yitzhak-b-shmuel-b-marta» ∧ ((d ∧ k → r ∨ a))

theorem criterion (d k r a : Prop) (h : test «rav-zera» «rav-yitzhak-b-shmuel-b-marta» d k r a) (q : d ∧ k) :
    (¬r → a) ∧ (¬a → r) := by
  simp [test,«rav-zera»,«rav-yitzhak-b-shmuel-b-marta»] at * <;> grind

theorem boundary (d k : Prop) :
    test «rav-zera» «rav-yitzhak-b-shmuel-b-marta» d k False True ∧ ¬test «rav-zera» «rav-yitzhak-b-shmuel-b-marta» d k False False ↔ d ∧ k := by
  simp [test,«rav-zera»,«rav-yitzhak-b-shmuel-b-marta»] at * <;> grind

end Talmud.PracticeAsPrecedent
