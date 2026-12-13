import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 29a:23-27. Rabbi Tanhum’s reported permission to continue is reconciled with repetition by earlier recollection.
MODEL: Test repair of the omitted request before the later blessing in individual prayer, contrasting the proposed congregational explanation.
-/
namespace Talmud.RainRequestOpportunity
open Catalog

def test (v : Person) (r s : Nat) := v=«rabbi-tanchum» ∧ (r<s)

theorem criterion (r s k : Nat) (h : test «rabbi-tanchum» r s) :
    test «rabbi-tanchum» (r+k) s ↔ k<s-r := by
  simp [test] at * <;> grind

theorem boundary (r s : Nat) (c : Prop) :
    (test «rabbi-tanchum» r s ↔ c) ∧ (test «rabbi-tanchum» s s ↔ c) → s≤r := by
  simp [test] at * <;> grind

end Talmud.RainRequestOpportunity
