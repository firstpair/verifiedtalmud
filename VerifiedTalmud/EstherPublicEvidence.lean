import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 7a:16. Rabbi Akiva’s inference from universal favor faces Rabbi Elazar’s alternative of perceived shared identity.
MODEL: Model a finite audience with some publicly accounted-for reactions and the remainder unaccounted for by this route. In a two-route reconstruction the remainder requires an additional source of knowledge. No assertion about actual inspiration.
-/
namespace Talmud.EstherPublicEvidence
open Catalog

def test (v w : Person) (n p r : Nat) := v=«rabbi-akiva» ∧ w=«rabbi-elazar-b-pedat» ∧ (p≤n ∧ r=n-p)

theorem criterion (n p r : Nat) (h : test «rabbi-akiva» «rabbi-elazar-b-pedat» n p r) :
    (r=0 ↔ n=p) ∧ (0<r ↔ p<n) := by
  simp [test,«rabbi-akiva»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (n p r k : Nat) (h : test «rabbi-akiva» «rabbi-elazar-b-pedat» n p r) (q : k≤r) :
    test «rabbi-akiva» «rabbi-elazar-b-pedat» n (p+k) (r-k) ∧ (p+k=n ↔ k=r) := by
  simp [test,«rabbi-akiva»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.EstherPublicEvidence
