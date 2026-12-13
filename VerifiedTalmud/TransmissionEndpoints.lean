import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:2:5. Rabbi Yoḥanan prefers a full chain to Moses and allows the first or last when it cannot be traced.
MODEL: Use a chain of distinct positions from zero through the final index. Test permitted single-source fallback when a full chain is unavailable.
-/
namespace Talmud.TransmissionEndpoints
open Catalog

def test (v : Person) (last chosen : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (chosen=0 ∨ chosen=last)

theorem criterion (l : Nat) :
    (∃ c, c≤l ∧ ¬test «rabbi-yochanan-b-napacha» l c) ↔ 2≤l := by
  constructor
  · rintro ⟨c,k,x⟩
    simp [test] at x <;> omega
  · intro h
    exact ⟨1,by simp [test] <;> omega⟩

theorem boundary (l c : Nat) (h : c≤l) :
    test «rabbi-yochanan-b-napacha» l (l-c) ↔ test «rabbi-yochanan-b-napacha» l c := by
  simp [test] at * <;> grind

end Talmud.TransmissionEndpoints
