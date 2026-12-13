import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 65b:2-7. The response to the challenge to Rav distinguishes eligibility to marry elsewhere from collection under Meir’s treatment of movables.
MODEL: In the conflicting claims case test the two-document prerequisite to recovering from the bundle. This is the reply’s reading, not a resolution of the later dispute.
-/
namespace Talmud.BundleEvidence
open Catalog

def collectionGate (v : Person) (first second : Prop) :=
  v=«rabbi-meir» ∧ first ∧ second

theorem lastDocument (a b : Prop) :
    ¬collectionGate «rabbi-meir» a b ∧ collectionGate «rabbi-meir» a True ↔ a ∧ ¬b := by
  simp [collectionGate] <;> grind

theorem independence :
    ¬∃ f : Prop → Prop, ∀ a b, collectionGate «rabbi-meir» a b ↔ f True := by
  rintro ⟨f,h⟩; have a:=h True True; have b:=h False True; simp [collectionGate] at a b; grind

end Talmud.BundleEvidence
