import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 76a:7. Rabbi Yose bar Ḥanina permits combination only toward the larger threshold.
MODEL: Use common units for the two amounts. Count individual liability on the stricter scale separately.
-/
namespace Talmud.CombinedLeaves
open Catalog

def test (v : Person) (wet dry small large : Nat) := v=«rabbi-yose-b-chanina» ∧ (wet≥small ∨ wet+dry≥large)

theorem bridging (w d s l : Nat) (h : w<s) (_k : d<l) :
    test «rabbi-yose-b-chanina» w d s l ↔ l-d≤w := by
  simp [test] at * <;> omega

theorem possible (s l : Nat) (k : s≤l) :
    (∃ w d, w<s ∧ d<l ∧ test «rabbi-yose-b-chanina» w d s l) ↔ 2≤s := by
  constructor
  · rintro ⟨w,d,a,b,c⟩; unfold test at c; omega
  · intro h; exact ⟨1,l-1,by omega,by omega,by simp [test]; omega⟩

end Talmud.CombinedLeaves
