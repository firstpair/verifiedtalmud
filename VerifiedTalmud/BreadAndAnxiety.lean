import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 48b:19. Eliezer the Great identifies bread in hand with worry about tomorrow as a sign of little faith.
MODEL: Track only the stated sufficient condition using a positive bread count. Do not treat its absence as proof of faith.
-/
namespace Talmud.BreadAndAnxiety
open Catalog

def test (v : Person) (stock spent : Nat) (worry : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ 0<stock-spent ∧ worry

theorem criterion (s b k : Nat) (w : Prop) (_h : test «rabbi-eliezer-b-hyrcanus» s b w) :
    ¬test «rabbi-eliezer-b-hyrcanus» s (b+k) w ↔ s-b≤k := by
  simp [test] at * <;> grind

theorem boundary (s b : Nat) (w : Prop) :
    test «rabbi-eliezer-b-hyrcanus» (s+1) b w ∧ ¬test «rabbi-eliezer-b-hyrcanus» s b w ↔ s=b ∧ w := by
  simp [test] at * <;> grind

end Talmud.BreadAndAnxiety
