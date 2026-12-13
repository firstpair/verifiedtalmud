import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 157a:9. Rav Ḥana's proof from contested succession, developed in :10. Compare the alternative route proposed in :11.
MODEL: Isolate the after-acquired property, with the father's prior death necessary for succession. Repayment duty is a candidate independent ground, not assumed enforceable.
-/
namespace Talmud.InheritedLien
open Catalog

def reaches (v : Person) (fatherFirst lien other : Prop) :=
  v=«rav-chana» ∧ fatherFirst ∧ (lien ∨ other)

theorem informative (l d : Prop) :
    (reaches «rav-chana» True l d ∧ ¬ reaches «rav-chana» False l d) ↔ l ∨ d := by
  simp [reaches]

theorem proofCondition (d : Prop) :
    (∀ l, reaches «rav-chana» True l d → l) ↔ ¬d := by
  simp [reaches]
  constructor
  · intro h; simpa using h False
  · intro h l; grind

theorem rival :
    reaches «rav-chana» True False True ∧ ¬ reaches «rav-chana» False False True := by
  simp [reaches]

end Talmud.InheritedLien
