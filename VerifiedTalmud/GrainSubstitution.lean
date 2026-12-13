import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 42b:11-12. Rav Pappa replaces Rav Yosef’s barley with wheat in a three-part account.
MODEL: Compare only textual proportions in abstract integer units, holding the two unchanged shares fixed.
-/
namespace Talmud.GrainSubstitution
open Catalog

def test (v : Person) (barley wheat common : Nat) := (v=«rav-yosef-b-chiyya» ∧ barley=common ∧ wheat=0) ∨ (v=«rav-pappa» ∧ wheat=common ∧ barley=0)

theorem distinct (b w c : Nat) :
    test «rav-yosef-b-chiyya» b w c ∧ test «rav-pappa» b w c ↔ b=0 ∧ w=0 ∧ c=0 := by
  simp [test,«rav-yosef-b-chiyya»,«rav-pappa»] at * <;> omega

theorem invariant (b w c : Nat) (h : test «rav-yosef-b-chiyya» b w c ∨ test «rav-pappa» b w c) :
    b+w+2*c=3*c ∧ (test «rav-yosef-b-chiyya» b w c ↔ test «rav-pappa» w b c) := by
  simp [test,«rav-yosef-b-chiyya»,«rav-pappa»] at * <;> omega

end Talmud.GrainSubstitution
