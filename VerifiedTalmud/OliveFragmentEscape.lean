import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 121b:2. Hizkiyya denies inevitability by considering fragments under an olive in volume.
MODEL: For two fragments use natural units with an olive of size k. A larger number of pieces may still be possible.
-/
namespace Talmud.OliveFragmentEscape
open Catalog

def test (v : Person) (a b k : Nat) := v=«hizkiyah-b-hiyya» ∧ (a<k ∧ b<k)

theorem criterion (a b k : Nat) (h : test «hizkiyah-b-hiyya» a b k) (s : k≤a+b) :
    0<a ∧ 0<b ∧ a+b+2≤2*k := by
  simp [test] at * <;> grind

theorem boundary (n k : Nat) :
    (∃ a b : Nat, a+b=n ∧ test «hizkiyah-b-hiyya» a b k) ↔ n+2≤2*k := by
  simp [test] at * <;> constructor
  · rintro ⟨a,b,h⟩
    omega
  · intro h
    exact ⟨n/2,n-n/2,by omega⟩

end Talmud.OliveFragmentEscape
