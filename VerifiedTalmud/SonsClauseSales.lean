import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 53a:7-8. Rava resolves a sale to the husband by analogy to third-party sale, distinguishing waiver.
MODEL: Count preserved sons’ clauses in independent contracts, comparing his resolution with the discarded waiver analogy.
-/
namespace Talmud.SonsClauseSales
open Catalog

def test (v : Person) (others husband waiver files saved : Nat) := v=«rava» ∧ files=others+husband+waiver ∧ saved=others+husband

theorem criterion (o h w f s : Nat) (a : test «rava» o h w f s) :
    s-o=h ∧ f-s=w := by
  simp [test] at * <;> grind

theorem boundary (o h w f s k : Nat) (a : test «rava» o h w f s) :
    test «rava» (o+k) (h-k) w f s ↔ k≤h := by
  simp [test] at * <;> grind

end Talmud.SonsClauseSales
