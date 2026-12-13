import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 16:1:9. Rabbi Tarfon contrasts with the reading requiring removal of the divine Names from the specified writings.
MODEL: Count the Names left intact separately under each reading for a finite collection of such texts. Track two disjoint parts without inferring rules about other books.
-/
namespace Talmud.TarfonNameRemoval
open Catalog

def test (v : Person) (a b k : Nat) := v=«rabbi-tarfon» ∧ (k=0 ∧ k≤a+b)

theorem criterion (a b k : Nat) (h : test «rabbi-tarfon» a b k) :
    k≠a+b ↔ 0<a ∨ 0<b := by
  simp [test] at * <;> grind

theorem boundary (a b x y : Nat) (h : test «rabbi-tarfon» a b (x+y)) :
    test «rabbi-tarfon» a 0 x ∧ test «rabbi-tarfon» 0 b y ∧ a+b-(x+y)=(a-x)+(b-y) := by
  simp [test] at * <;> grind

end Talmud.TarfonNameRemoval
