import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 94a:1-3. Rav Sheshet’s inference to a single initial witness is answered by the possibility of a discredited pair.
MODEL: Fix a later pair. Compare ordinary contradiction with disqualification of the earlier witnesses, using only the cited alternatives.
-/
namespace Talmud.WitnessDefeat
open Catalog

def test (v : Person) (initial : Nat) (discredit : Prop) := v=«rav-sheshet» ∧ (initial=1 ∨ (initial=2 ∧ discredit))

theorem necessity (d : Prop) :
    (∀ n, test «rav-sheshet» n d → n=1) ↔ ¬d := by
  constructor
  · intro h a; have k:=h 2 ⟨rfl,Or.inr ⟨rfl,a⟩⟩; omega
  · intro h n k; unfold test at k; grind

theorem countermodel (d : Prop) :
    test «rav-sheshet» 1 d ∧ test «rav-sheshet» 2 d ↔ d := by
  simp [test] at * <;> grind

end Talmud.WitnessDefeat
