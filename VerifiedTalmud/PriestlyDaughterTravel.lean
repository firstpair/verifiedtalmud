import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:7:19. Yose bar Mamal excludes priestly daughters from the travel restriction based on impurity despite the broader decree.
MODEL: Compare a screen excluding all priestly travelers with the limited priestly scope. Track only this ground for restricting departure.
-/
namespace Talmud.PriestlyDaughterTravel
open Catalog

def test (v : Person) (priests daughters others passing : Nat) := v=«rebbi-yose-b-mamal» ∧ passing+priests=priests+daughters+others

theorem criterion (p d o x : Nat) (h : test «rebbi-yose-b-mamal» p d o x) :
    x-o=d ∧ (x=p+d+o ↔ p=0) := by
  simp [test] at * <;> grind

theorem boundary (p d o x k : Nat) (h : test «rebbi-yose-b-mamal» p d o x) :
    test «rebbi-yose-b-mamal» (p+k) (d-k) o (x-k) ∧ x-k+(p+k)=x+p ↔ k≤d := by
  simp [test] at * <;> grind

end Talmud.PriestlyDaughterTravel
