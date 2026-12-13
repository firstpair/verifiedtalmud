import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 21b:14. The reconciliation assigns the two reports on silver to opposite sides of Solomon’s marriage.
MODEL: Use ordered times for the earlier report, marriage and later report. Follow the supplied English ordering without imputing a monetary value to stones. Record strict precedence in discrete slots.
-/
namespace Talmud.SolomonSilverIntervals
open Catalog

def test (v : Person) (a b m : Nat) := v=«king-solomon» ∧ (a<m ∧ m<b)

theorem criterion (a b : Nat) :
    (∃ m : Nat, test «king-solomon» a b m) ↔ a+2≤b := by
  simp [test] <;> constructor
  · rintro ⟨m,h⟩
    omega
  · intro h
    exact ⟨a+1,by omega⟩

theorem boundary (a b m n : Nat) (h : test «king-solomon» a b m) (q : test «king-solomon» a b n) :
    (m≠n → 3≤b-a) ∧ (b-a=2 → m=n) := by
  simp [test] at * <;> grind

end Talmud.SolomonSilverIntervals
