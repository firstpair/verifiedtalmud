import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 54a:8-12. The replies distinguish the preexisting space of Gehenna, its fire and ordinary fire.
MODEL: Order their stated dates by stages, with creation of the world between the first two. Distances are abstract ordinal steps.
-/
namespace Talmud.PrimordialFireChronology
open Catalog

def test (s c g o : Nat) := s<c ∧ c<g ∧ g<o

theorem criterion (s c g o : Nat) (q : test s c g o) :
    s+3≤o ∧ s+2≤g := by
  simp [test] at * <;> grind

theorem boundary (s c g o : Nat) (q : test s c g o) :
    o-s=3 ↔ c=s+1 ∧ g=c+1 ∧ o=g+1 := by
  simp [test] at * <;> grind

end Talmud.PrimordialFireChronology
