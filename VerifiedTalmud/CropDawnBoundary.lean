import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 5b:4. Resh Lakish distinguishes the sixteenth at dawn from earlier days even before the omer is brought.
MODEL: Use a clock beginning before dawn of the sixteenth with the omer presentation strictly later. Track only the disputed interval of post-fact acceptance.
-/
namespace Talmud.CropDawnBoundary
open Catalog

def test (v : Person) (d o t : Nat) := v=«rabbi-shimon-b-lakish» ∧ (d≤t ∧ t<o)

theorem criterion (d o t k : Nat) (h : test «rabbi-shimon-b-lakish» d o t) :
    test «rabbi-shimon-b-lakish» d o (t+k) ↔ k<o-t := by
  simp [test] at * <;> grind

theorem boundary (d o t : Nat) (h : test «rabbi-shimon-b-lakish» d o t) :
    o-d=(t-d)+(o-t) ∧ 0<o-d ∧ ¬test «rabbi-shimon-b-lakish» o o t := by
  simp [test] at * <;> grind

end Talmud.CropDawnBoundary
