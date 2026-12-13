import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 40a:4. Rabbi Yoḥanan contrasts mere worship with an act upon another’s animal.
MODEL: Track the cited restriction on a collection of another’s animals. Disjoint counts for mere worship and qualifying acts only.
-/
namespace Talmud.IdolActDistinction
open Catalog

def test (v : Person) (mere acted free total : Nat) := v=«rabbi-yochanan-b-napacha» ∧ mere+acted=total ∧ free=mere

theorem criterion (m a f t : Nat) (h : test «rabbi-yochanan-b-napacha» m a f t) :
    f<t ↔ a>0 := by
  simp [test] at * <;> grind

theorem boundary (m a f t k : Nat) (h : test «rabbi-yochanan-b-napacha» m a f t) :
    test «rabbi-yochanan-b-napacha» (m-k) (a+k) (f-k) t ↔ k≤m := by
  simp [test] at * <;> grind

end Talmud.IdolActDistinction
