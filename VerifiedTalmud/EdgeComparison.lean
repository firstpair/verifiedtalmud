import VerifiedTalmud.Catalog

namespace Talmud.EdgeComparison
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 3:5:1.
MODELING: Compare the single-act count for all five beard edges with Makkot 20a:10–11. Keep Jerusalem’s Eleazar unindexed, since Bavli explicitly spells Eliezer. One applicable act per case. -/

def anonymousCount (n : Nat) := 5*n
def jerusalemCount (n : Nat) := n
def parallel (p : Person) (n count : Nat) :=
  p = Person.eliezer ∧ count = n

theorem parallelAgreement (n c : Nat) (h : parallel Person.eliezer n c) :
    c = jerusalemCount n ∧ anonymousCount n = c + 4*n := by
  simp [jerusalemCount, anonymousCount, h.2]
  <;> omega

theorem reverseTest (n c : Nat) (h : parallel Person.eliezer n c) :
    anonymousCount n = c ↔ n = 0 := by
  rw [h.2]
  unfold anonymousCount
  omega

end Talmud.EdgeComparison
