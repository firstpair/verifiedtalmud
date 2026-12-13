import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 25b:1-2. The baraita contrasts one, two and three draughts and praises two as good manners.
MODEL: For several cups each taken in one of these ways, distinguish an average of two from compliance for every cup.
-/
namespace Talmud.CupEtiquetteCounts
open Catalog

def test (single double triple : Nat) := single+2*double+3*triple=2*(single+double+triple)

theorem criterion (s d t : Nat) :
    test s d t ↔ s=t := by
  simp [test] at * <;> grind

theorem boundary (s d t : Nat) (_h : test s d t) :
    d<s+d+t ↔ 0<s ∧ 0<t := by
  simp [test] at * <;> grind

end Talmud.CupEtiquetteCounts
