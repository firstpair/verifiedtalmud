import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 110b:9. Rabba derives the paternal link in sibling inheritance by comparison with Jacob’s sons.
MODEL: Use Jacob as the named exemplar. Compare equal father identifiers among siblings with no prior heirs. No actual genealogy is inferred.
-/
namespace Talmud.PaternalAnalogy
open Catalog

def test (v : Person) (exemplar : Person) (f g : Nat) := v=«rabbah-b-nachmani» ∧ exemplar=«jacob» ∧ f=g

theorem transitive (a b c : Nat) (h : test «rabbah-b-nachmani» «jacob» a b) (k : test «rabbah-b-nachmani» «jacob» c b) :
    test «rabbah-b-nachmani» «jacob» a c ∧ test «rabbah-b-nachmani» «jacob» c a := by
  simp [test,«rabbah-b-nachmani»,«jacob»] at * <;> omega

theorem exclusion (a b c : Nat) (h : a≠b) :
    ¬(test «rabbah-b-nachmani» «jacob» a c ∧ test «rabbah-b-nachmani» «jacob» b c) := by
  simp [test,«rabbah-b-nachmani»,«jacob»] at * <;> omega

end Talmud.PaternalAnalogy
