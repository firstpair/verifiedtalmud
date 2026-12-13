import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 152a:4-6. Rav’s cases of deathbed gifts differ by acquisition and Shmuel’s by language strengthening the recipient’s rights.
MODEL: Treat the two distinctions as candidate tests of the reported positive cases. Independent toggles compare the proposed explanations rather than extending either decision to all documents.
-/
namespace Talmud.DyingGiftAcquisitionConflict
open Catalog

def test (v : Person) (a k : Prop) := (v=«rav» ∧ a) ∨ (v=«shmuel-(amora)» ∧ k)

theorem criterion (a k : Prop) :
    (test «rav» a k ↔ test «shmuel-(amora)» a k) ↔ (a ∧ k ∨ ¬a ∧ ¬k) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a k : Prop) (h : test «rav» a k) (q : ¬test «shmuel-(amora)» a k) :
    test «shmuel-(amora)» (¬a) (¬k) ∧ ¬test «rav» (¬a) (¬k) ∧ test «rav» a (¬k) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.DyingGiftAcquisitionConflict
