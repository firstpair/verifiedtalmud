import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 13b:16. The exposition takes Moses’ word today to indicate exact completion of 120 years.
MODEL: Use year indices and matching birthday and terminal dates represented by a common day code. This abstracts from calendar conversion.
-/
namespace Talmud.MosesCompletedYears
open Catalog

def test (v : Person) (b y d t : Nat) := v=«moses» ∧ (y=b+120 ∧ d=t)

theorem criterion (b y d t : Nat) (h : test «moses» b y d t) :
    y-1-b=119 ∧ ¬test «moses» b (y-1) d t := by
  simp [test] at * <;> grind

theorem boundary (b y d t u v : Nat) (h : test «moses» b y d t) (q : test «moses» u y v t) :
    b=u ∧ d=v := by
  simp [test] at * <;> grind

end Talmud.MosesCompletedYears
