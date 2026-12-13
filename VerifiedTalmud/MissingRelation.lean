import VerifiedTalmud.Catalog

namespace Talmud.MissingRelation
open Catalog

/- SOURCE: Yevamot 21a:18–20.
MODELING: The four categories in Rav’s tradition are distinct. Label the three named categories 0 through 2 and Zeiri’s proposal 3. Keep Rav’s reason for excluding that proposal distinct from the mere cardinality constraint. -/

def completion (p : Person) (fourth : Nat) :=
  3≤fourth ∧ ((p=rav ∧ fourth≠3) ∨ (p=«zeiri» ∧ fourth=3))

theorem room (n : Nat) : (∃ k, k<n ∧ completion rav k) ↔ 5≤n := by
  have x : rav ≠ «zeiri» := by decide
  unfold completion
  constructor
  · rintro ⟨k,h⟩; grind
  · intro h; exact ⟨4,by grind⟩

theorem partition (k : Nat) : ((completion rav k ∨ completion «zeiri» k) ↔ 3≤k) ∧ ¬(completion rav k ∧ completion «zeiri» k) := by
  have x : rav ≠ «zeiri» := by decide
  unfold completion; grind

end Talmud.MissingRelation
