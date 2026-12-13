import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 45b:2. Rabbi Meir distinguishes return of burnt-offering remnants from incense remnants.
MODEL: Count only the two classes of fallen remnants in the teaching.
-/
namespace Talmud.ReturnedRemnants
open Catalog

def test (v : Person) (burnt incense total returned : Nat) := v=«rabbi-meir» ∧ total=burnt+incense ∧ returned+incense=total

theorem criterion (b i t r : Nat) (h : test «rabbi-meir» b i t r) :
    r=b ∧ (r<t ↔ i>0) := by
  simp [test] at * <;> grind

theorem boundary (b i t r k : Nat) (h : test «rabbi-meir» b i t r) :
    test «rabbi-meir» b (i+k) (t+k) r ∧ ¬test «rabbi-meir» (b+k+1) i (t+k+1) r := by
  simp [test] at * <;> grind

end Talmud.ReturnedRemnants
