import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 53a:7. Rav and Samuel disagree over the primary name of the same ruler. The assignments are anonymous.
MODEL: two catalog labels may denote one subject. Test the identifiability of a primary name from that fact.
-/
namespace Talmud.RoyalAliases
open Catalog

def pair (a b : Person) :=
  (a = «amraphel» ∧ b = «nimrod») ∨ (a = «nimrod» ∧ b = «amraphel»)

def reported (f : Person → Person) := pair (f «rav») (f «shmuel-(amora)»)

theorem commonSubject {α : Type} (denotes : Person → α) (f : Person → Person)
    (r : reported f) :
    (denotes (f «rav») = denotes (f «shmuel-(amora)»)) ↔
    (denotes «amraphel» = denotes «nimrod») := by
  unfold reported pair at r
  grind

theorem indistinguishable {α : Type} (denotes : Person → α)
    (same : denotes «amraphel» = denotes «nimrod») :
    ∃ f g, reported f ∧ reported g ∧ f «rav» ≠ g «rav» ∧
      ∀ p, denotes (f p) = denotes (g p) := by
  refine ⟨fun p => if p = «rav» then «amraphel» else «nimrod»,
    fun p => if p = «rav» then «nimrod» else «amraphel»,?_,?_,?_,?_⟩
  · simp [reported,pair,«rav»,«shmuel-(amora)»]
  · simp [reported,pair,«rav»,«shmuel-(amora)»]
  · simp [«amraphel»,«nimrod»]
  · intro p
    by_cases b : p = «rav» <;> simp [b,same]

end Talmud.RoyalAliases
