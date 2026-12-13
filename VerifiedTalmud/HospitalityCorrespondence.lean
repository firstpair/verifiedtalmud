import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 86b:11. Rav as reported by Rav Yehuda pairs Abraham’s direct acts with direct provision and delegated acts with delegated provision.
MODEL: For matched acts take personal and delegated as exhaustive alternatives. The pairing itself is given.
-/
namespace Talmud.HospitalityCorrespondence
open Catalog

def test (v : Person) (host : Person) (direct reward : Nat → Prop) := v=«rav» ∧ host=«abraham» ∧ ∀ i, (direct i → reward i) ∧ (¬direct i → ¬reward i)

theorem criterion (a b c : Nat → Prop) (h : test «rav» «abraham» a b) (k : test «rav» «abraham» a c) :
    ∀ i, b i ↔ c i := by
  simp [test,«rav»,«abraham»] at * <;> grind

theorem boundary (a b : Nat → Prop) (h : test «rav» «abraham» a b) (i j : Nat) :
    (a i ↔ a j) ↔ (b i ↔ b j) := by
  simp [test,«rav»,«abraham»] at * <;> grind

end Talmud.HospitalityCorrespondence
