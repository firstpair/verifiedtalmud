import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 12b:2. Rava identifies the seventh feast day as Sabbath.
MODEL: Represent consecutive days by natural numbers with Sabbath residue zero modulo seven. Day one is six offsets before day seven.
-/
namespace Talmud.FeastSeventhDay
open Catalog

def test (v : Person) (first : Nat) := v=«rava» ∧ (first+6)%7=0

theorem criterion (f : Nat) :
    test «rava» f ↔ f%7=1 := by
  simp [test] at * <;> omega

theorem boundary (f k : Nat) (_h : test «rava» f) (_l : k<7) :
    (f+k)%7=0 ↔ k=6 := by
  simp [test] at * <;> omega

end Talmud.FeastSeventhDay
