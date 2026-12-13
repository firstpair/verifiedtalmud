import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 7:2:7. Rabbi Yohanan excludes even a minimal foreign attachment from the unadulterated class.
MODEL: Track two nonnegative counts of extraneous material and hold the other burial conditions fixed.
-/
namespace Talmud.DecayForeignAttachment
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (a+b=0)

theorem criterion (a b : Nat) :
    test «rabbi-yochanan-b-napacha» a b ↔ test «rabbi-yochanan-b-napacha» a 0 ∧ test «rabbi-yochanan-b-napacha» 0 b := by
  simp [test] at * <;> grind

theorem boundary (a b k : Nat) (q : k≤a) :
    test «rabbi-yochanan-b-napacha» (a-k) (b+k) ↔ test «rabbi-yochanan-b-napacha» a b := by
  simp [test] at * <;> grind

end Talmud.DecayForeignAttachment
