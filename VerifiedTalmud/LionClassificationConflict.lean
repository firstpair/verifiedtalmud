import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 16b:3-5. Shmuel’s public-domain distinction rests on whether the lion acts in the ordinary way for its own meal.
MODEL: Compare the two reported modes for immediate consumption. The challenge from provisioning offspring tests whether the same classification transfers from a different purpose. Model only removal of the ordinary-eating exemption.
-/
namespace Talmud.LionClassificationConflict
open Catalog

def test (v : Person) (r a t : Prop) := v=«shmuel-(amora)» ∧ (a ∧ ¬(r ∧ t))

theorem criterion (a t : Prop) :
    test «shmuel-(amora)» False a t ∧ ¬test «shmuel-(amora)» True a t ↔ a ∧ t := by
  simp [test] at * <;> grind

theorem boundary (r t : Prop) :
    test «shmuel-(amora)» r True t ∧ ¬test «shmuel-(amora)» r False t ↔ ¬r ∨ ¬t := by
  simp [test] at * <;> grind

end Talmud.LionClassificationConflict
