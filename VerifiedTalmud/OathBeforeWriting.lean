import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 17b:3-5. Rava requires daytime writing. The passage adds textual order and prior acceptance of the oath.
MODEL: Fix a single writing time and an exclusive dusk boundary. Test only the listed conditions.
-/
namespace Talmud.OathBeforeWriting
open Catalog

def test (v : Person) (dawn dusk oath writing : Nat) (ordered : Prop) := v=«rava» ∧ dawn≤writing ∧ writing<dusk ∧ oath<writing ∧ ordered

theorem earliest (d s o w : Nat) (p : Prop) (h : test «rava» d s o w p) :
    test «rava» d s o (max d (o+1)) p := by
  simp [test] at * <;> grind

theorem delay (d s o w k : Nat) (p : Prop) (h : test «rava» d s o w p) :
    ¬test «rava» d s o (w+k) p ↔ s-w≤k := by
  simp [test] at * <;> grind

end Talmud.OathBeforeWriting
