import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 13a:4-6. The baraita’s cloth exception is reconciled by appeal to Abaye’s thick-cloth distinction.
MODEL: Represent the three cases discussed by the separate discharge category z, the listed hard alternatives h and a cloth c qualified by thickness t. Test which cases the cited exceptions cover, not practical guidance.
-/
namespace Talmud.ClothExceptionReading
open Catalog

def test (v : Person) (z h c t : Prop) := v=«abaye» ∧ (z ∨ h ∨ (c ∧ t))

theorem criterion (z h c : Prop) :
    test «abaye» z h c True ∧ ¬test «abaye» z h c False ↔ ¬z ∧ ¬h ∧ c := by
  simp [test] at * <;> grind

theorem boundary (h c t : Prop) :
    test «abaye» True h c t ∧ ¬test «abaye» False h c t ↔ ¬h ∧ (¬c ∨ ¬t) := by
  simp [test] at * <;> grind

end Talmud.ClothExceptionReading
