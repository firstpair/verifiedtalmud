import VerifiedTalmud.Catalog
/-! 121a:6–8. Compare two explanations for 15 Av. Model a generation limit and an oath restricted to the original speakers. Do not identify the two historical groups. -/
namespace Talmud.TwoGenerations
open Catalog

def obstacle (p : Person) (first signer : Prop) :=
  p = «shmuel-(amora)» ∧ first ∨ p = «rabbi-yochanan-b-napacha» ∧ signer
theorem separate (a b : Prop) :
    (obstacle «shmuel-(amora)» a b ↔ obstacle «rabbi-yochanan-b-napacha» a b) ↔ (a ↔ b) := by
  simp [obstacle,show «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» by decide,show «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» by decide]
theorem free (a b : Prop) : (¬obstacle «shmuel-(amora)» a b ∧ ¬obstacle «rabbi-yochanan-b-napacha» a b) ↔ ¬a ∧ ¬b := by
  simp [obstacle,show «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» by decide,show «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» by decide]
theorem identifiable (p : Person) (h : obstacle p False True) : p = «rabbi-yochanan-b-napacha» :=
  (h.resolve_left (fun u => u.2)).1

end Talmud.TwoGenerations
