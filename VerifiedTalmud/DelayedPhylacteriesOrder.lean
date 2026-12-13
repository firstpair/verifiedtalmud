import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 14b:16-23. Rav’s recitation before tefillin is explained by the messenger’s delay.
MODEL: Use ordered stages after washing. Recite at the planned time, place tefillin on arrival, and pray after both. The baraita illustrates the opposite order.
-/
namespace Talmud.DelayedPhylacteriesOrder
open Catalog

def test (v : Person) (s a p : Nat) := v=«rav» ∧ (s<a ∧ a<p)

theorem criterion (s a p : Nat) (q : test «rav» s a p) :
    s+2≤p ∧ p-s=(a-s)+(p-a) := by
  simp [test] at * <;> grind

theorem boundary (s a p k : Nat) (q : test «rav» s a p) :
    test «rav» s (a+k) p ↔ k<p-a := by
  simp [test] at * <;> grind

end Talmud.DelayedPhylacteriesOrder
