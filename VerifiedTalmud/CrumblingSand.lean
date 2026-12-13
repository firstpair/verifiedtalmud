import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 88a:7-9. Two placements of Rabbi Yoḥanan’s criterion differ on material that crumbles by hand.
MODEL: Follow the English explanation of which version accepts the intermediate case. Grade zero needs nothing, one hand pressure, two a tool.
-/
namespace Talmud.CrumblingSand
open Catalog

def test (v : Person) (version grade : Nat) := v=«rabbi-yochanan-b-napacha» ∧ grade+version≤2

theorem dispute (n : Nat) :
    test «rabbi-yochanan-b-napacha» 1 n ∧ ¬test «rabbi-yochanan-b-napacha» 2 n ↔ n=1 := by
  simp [test] at * <;> omega

theorem uniform (n : Nat) :
    (∀ k, 1≤k → k≤2 → test «rabbi-yochanan-b-napacha» k n) ↔ n=0 := by
  constructor
  · intro h; have q:=h 2 (by omega) (by omega); unfold test at q; omega
  · intro h k a b; exact ⟨rfl,by omega⟩

end Talmud.CrumblingSand
