import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 4:1:3. The allocation by lot attributed to Joshua pairs tribal names with allotments from two urns.
MODEL: Count draws without replacement. Track only pairing, leaving valuation payments and the Urim and Tummim separate.
-/
namespace Talmud.JoshuaPairedUrns
open Catalog

def test (v : Person) (a b k x y : Nat) := v=«joshua» ∧ (a=k+x ∧ b=k+y)

theorem criterion (a b k x y : Nat) (h : test «joshua» a b k x y) :
    (x=y ↔ a=b) ∧ (x<y ↔ a<b) := by
  simp [test] at * <;> grind

theorem boundary (a b k x y : Nat) (h : test «joshua» a b k x y) :
    x=0 ∨ y=0 ↔ k=min a b := by
  simp [test] at * <;> grind

end Talmud.JoshuaPairedUrns
