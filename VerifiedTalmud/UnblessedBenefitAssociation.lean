import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 102a:11-12. The gloss connects unblessed benefit with companionship of Jeroboam son of Nebat, the corrupter.
MODEL: Test the stated analogy across two separate occasions. Count each blessing only for the corresponding benefit.
-/
namespace Talmud.UnblessedBenefitAssociation
open Catalog

def test (v : Person) (useA blessA useB blessB : Prop) := v=«yerovam-(son-of-nebat)» ∧ (useA ∧ ¬blessA ∨ useB ∧ ¬blessB)

theorem criterion (a b c d : Prop) :
    ¬test «yerovam-(son-of-nebat)» a b c d ↔ (a → b) ∧ (c → d) := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) :
    test «yerovam-(son-of-nebat)» a b c d ∧ ¬test «yerovam-(son-of-nebat)» a True c d ↔ a ∧ ¬b ∧ (c → d) := by
  simp [test] at * <;> grind

end Talmud.UnblessedBenefitAssociation
