import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 11b:4-6. Shmuel treats the four classes as released. Rav Asi requires recourse to the Sages.
MODEL: Count independent vows already in these classes with completed requests assumed successful. Omit questions of initial classification.
-/
namespace Talmud.ImpededVowRequest
open Catalog

def test (v : Person) (vows requests pending : Nat) := requests≤vows ∧ (v=«shmuel-(amora)» ∧ pending=0 ∨ v=«rav-assi» ∧ requests+pending=vows)

theorem criterion (v r a b : Nat) (_h : test «shmuel-(amora)» v r a) (_k : test «rav-assi» v r b) :
    a=b ↔ v=r := by
  simp [test,«shmuel-(amora)»,«rav-assi»] at * <;> grind

theorem boundary (v r a b : Nat) (_h : test «shmuel-(amora)» v r a) (_k : test «rav-assi» v r b) (x : Nat) :
    test «rav-assi» v (r+x) a ↔ x=b := by
  simp [test,«shmuel-(amora)»,«rav-assi»] at * <;> grind

end Talmud.ImpededVowRequest
