import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 124b:23-24. The proposed reading makes Rabbi Eliezer’s carrying clause a qualification on moving fragments.
MODEL: Within the movement case take a pair whose combined size suffices. Contrast an additional requirement of joint portability against a redundant inclusion of carrying.
-/
namespace Talmud.MovingCarriableFragments
open Catalog

def test (v : Person) (r m c : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (m ∧ (¬r ∨ c))

theorem criterion (m c : Prop) :
    test «rabbi-eliezer-b-hyrcanus» False m c ∧ ¬test «rabbi-eliezer-b-hyrcanus» True m c ↔ m ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (m c : Prop) (q : c → m) :
    (test «rabbi-eliezer-b-hyrcanus» False m c ↔ test «rabbi-eliezer-b-hyrcanus» True m c) ↔ (m ↔ c) := by
  simp [test] at * <;> grind

end Talmud.MovingCarriableFragments
