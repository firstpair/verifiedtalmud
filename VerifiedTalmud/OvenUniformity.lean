import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 63a:16. Rabbi Yehuda excludes a half-loaf half-wafer mixture from a single baked offering.
MODEL: Use the ten pieces of the English explanation. Allow substitution while preserving the piece count.
-/
namespace Talmud.OvenUniformity
open Catalog

def test (v : Person) (loaves wafers : Nat) := v=«rabbi-yehudah-b-ilai» ∧ loaves+wafers=10 ∧ (loaves=0 ∨ wafers=0)

theorem cost (l w x : Nat) (h : l+w=10) :
    (test «rabbi-yehudah-b-ilai» (l+x) (w-x) ∨ test «rabbi-yehudah-b-ilai» (l-x) (w+x)) ↔ x=l ∨ x=w := by
  simp [test] at * <;> omega

theorem worst (l w : Nat) (h : l+w=10) :
    (¬test «rabbi-yehudah-b-ilai» l w ↔ min l w>0) ∧ min l w≤5 ∧ (min l w=5 ↔ l=w) := by
  simp [test] at * <;> omega

end Talmud.OvenUniformity
