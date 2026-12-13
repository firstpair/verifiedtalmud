import VerifiedTalmud.Catalog
/-! 152b:4–5. Compare two successive written grants. Both or neither have an additional act of conveyance. -/
namespace Talmud.SuccessiveConveyances
open Catalog

def award (p : Person) (possess : Bool) (first second : Nat) :=
  if p = «rav» ∧ possess then first else second
theorem divide (a b : Nat) (k : Bool) :
    award «rav» k a b ≠ award «shmuel-(amora)» k a b ↔ k = true ∧ a ≠ b := by
  have h : «shmuel-(amora)» ≠ «rav» := by decide
  cases k <;> simp [award,h]
theorem reverse (a b : Nat) : award «rav» true a b = award «shmuel-(amora)» true b a := by
  have h : «shmuel-(amora)» ≠ «rav» := by decide
  simp [award,h]

end Talmud.SuccessiveConveyances
