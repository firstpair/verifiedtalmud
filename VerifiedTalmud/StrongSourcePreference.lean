import VerifiedTalmud.Catalog

namespace Talmud.StrongSourcePreference
open Catalog

/- SOURCE: Chagigah 10a:13.
MODELING: Read the proverb as counting surviving arguments, not literal objects. Shmuel's source withstands objection while every alternative in the comparison has a refutation. No broader soundness claim. -/

def comparison (p : Person) (alternatives : Nat) (defeated : Nat) (standing : Nat) := p=«shmuel-(amora)» ∧ defeated=alternatives ∧ standing+defeated=alternatives+1

theorem uniqueRemainder (alternatives : Nat) (defeated : Nat) (standing : Nat) : comparison «shmuel-(amora)» alternatives defeated standing → standing=1 ∧ standing+alternatives=defeated+1 := by
  unfold comparison at *
  grind

theorem dependenceOnExhaustiveRebuttal (alternatives : Nat) (defeated : Nat) (standing : Nat) : comparison «shmuel-(amora)» alternatives defeated standing → ∀ n k : Nat, n+1=defeated → k+n=alternatives+1 → k=2 ∧ standing<k := by
  unfold comparison at *
  grind

end Talmud.StrongSourcePreference
