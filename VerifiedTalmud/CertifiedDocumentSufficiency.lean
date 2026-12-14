import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 1:8:2. Rav’s report gives judicial certification as a sufficient reason to return an appraisal document.
MODEL: Compare possible decisions consistent with the implication, without assuming that absence of certification independently prohibits return.
-/
namespace Talmud.CertifiedDocumentSufficiency
open Catalog

def test (v : Person) (c r : Prop) := v=«rav» ∧ ((c → r))

theorem criterion (c r : Prop) :
    test «rav» c r ∧ test «rav» c (¬r) ↔ ¬c := by
  simp [test] at * <;> grind

theorem boundary (c r d s : Prop) (h : test «rav» c r) (q : test «rav» d s) (k : ¬(r ↔ s)) :
    ¬(c ∧ d) ∧ (c → ¬s) ∧ (d → ¬r) := by
  simp [test] at * <;> grind

end Talmud.CertifiedDocumentSufficiency
