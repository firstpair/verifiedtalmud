import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 20b:4. Rav Pappa reconciles Rav’s exclusion of salt with Shmuel’s inclusion by distinguishing two kinds.
MODEL: Use two salt classes with opposite suitability, without assigning either material by its physical properties. A consistent interpretation gives Rav the excluded kind and Shmuel the admitted kind.
-/
namespace Talmud.SaltBarrierReconciliation
open Catalog

def test (v : Person) (r s a : Prop) := v=«rav-pappa» ∧ (¬(r ↔ a) ∧ (s ↔ a))

theorem criterion (r s : Prop) :
    (∃ a : Prop, test «rav-pappa» r s a) ↔ ¬(r ↔ s) := by
  constructor
  · rintro ⟨a,h⟩
    simp [test] at h
    grind
  · exact fun h => ⟨s,rfl,h,Iff.rfl⟩

theorem boundary (r s a b : Prop) (h : test «rav-pappa» r s a) (q : test «rav-pappa» r s b) :
    (a ↔ b) ∧ ¬test «rav-pappa» s r a := by
  simp [test] at * <;> grind

end Talmud.SaltBarrierReconciliation
