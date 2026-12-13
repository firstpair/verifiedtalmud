import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 31a:19-21. Rav Nahman answers Rava’s challenge by appealing to immersion of ordinary items under a wave.
MODEL: For a wave of the stipulated volume or larger compare the no-intent rule with an intent requirement. Waiting for the wave supplies intent in the objection. Rava is the questioner, not assigned the final objection.
-/
namespace Talmud.WaveIntentObjection
open Catalog

def test (v w : Person) (r i : Prop) (x : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rava» ∧ (40≤x ∧ (r → i))

theorem criterion (i : Prop) :
    test «rav-nachman-b-yaakov» «rava» False i 40 ∧ ¬test «rav-nachman-b-yaakov» «rava» True i 40 ↔ ¬i := by
  simp [test,«rav-nachman-b-yaakov»,«rava»] at * <;> grind

theorem boundary (i : Prop) (x : Nat) :
    test «rav-nachman-b-yaakov» «rava» True i x ∧ test «rav-nachman-b-yaakov» «rava» False i x ↔ i ∧ 40≤x := by
  simp [test,«rav-nachman-b-yaakov»,«rava»] at * <;> grind

end Talmud.WaveIntentObjection
