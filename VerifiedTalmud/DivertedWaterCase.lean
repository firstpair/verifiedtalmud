import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 106a:8. Rav Pappa distinguishes spring water in place and water taken in a vessel from the disputed channel.
MODEL: Assume diverted and vessel cases are disjoint. Test extending the vessel restriction to a channel.
-/
namespace Talmud.DivertedWaterCase
open Catalog

def test (v : Person) (vessel channel extend : Prop) := v=«rav-pappa» ∧ ¬vessel ∧ (extend → ¬channel)

theorem criterion (v c : Prop) :
    test «rav-pappa» v c False ∧ ¬test «rav-pappa» v c True ↔ ¬v ∧ c := by
  simp [test] at * <;> grind

theorem boundary (v c : Prop) :
    test «rav-pappa» v c True ↔ test «rav-pappa» (v ∨ c) False False := by
  simp [test] at * <;> grind

end Talmud.DivertedWaterCase
