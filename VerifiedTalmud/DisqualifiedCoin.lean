import VerifiedTalmud.Catalog
/-! 9:3:2. DISPUTE invalidated currency with no physical crack. MODELING national and local withdrawal only. -/
namespace Talmud.DisqualifiedCoin
open Catalog

def tender (p : Person) (national : Prop) := p = «shmuel-(amora)» ∨ ¬ national

theorem split (n : Prop) : tender «shmuel-(amora)» n ∧ ¬ tender «rav-huna» n ↔ n := by
  have h : «rav-huna» ≠ «shmuel-(amora)» := by decide
  simp [tender,h]

theorem localCase (p : Person) : tender p False := .inr id

theorem uniform (p : Person) :
    (∀ n : Prop, tender p n) ↔ p = «shmuel-(amora)» := by
  constructor
  · intro t
    exact (t True).resolve_right (by simp)
  · exact fun e _ => .inl e

end Talmud.DisqualifiedCoin
