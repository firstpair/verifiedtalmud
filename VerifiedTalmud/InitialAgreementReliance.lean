import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 74a:1-2. Rabbi Eliezer’s restriction is explained by presumed reliance on an ineffective earlier agreement rather than fresh intent.
MODEL: Keep the earlier agreement ineffective and compare the two proposed inferences from awareness, testing only the new basis.
-/
namespace Talmud.InitialAgreementReliance
open Catalog

def test (v : Person) (k a n : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((k → n) ∧ (¬k → a) ∧ (a → ¬n))

theorem criterion (k a n : Prop) (h : test «rabbi-eliezer-b-hyrcanus» k a n) :
    (k ↔ n) ∧ (a ↔ ¬n) := by
  simp [test] at * <;> grind

theorem boundary (k a : Prop) :
    test «rabbi-eliezer-b-hyrcanus» k a True ∨ test «rabbi-eliezer-b-hyrcanus» k a False ↔ (k ↔ ¬a) := by
  simp [test] at * <;> grind

end Talmud.InitialAgreementReliance
