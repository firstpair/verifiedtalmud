import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 55b:4-6. Samuel invokes Rabbi Meir’s reinforcement of rabbinic enactments in response to the demai difficulty.
MODEL: Distinguish a general reinforcement premise from its two proposed applications to divorce formalities and demai restitution. Test whether one example proves the other.
-/
namespace Talmud.DemaiReinforcementBridge
open Catalog

def test (v w : Person) (r d f : Prop) := v=«shmuel-(amora)» ∧ w=«rabbi-meir» ∧ ((r → d) ∧ (r → f))

theorem criterion (r d : Prop) :
    test «shmuel-(amora)» «rabbi-meir» r d True ∧ ¬test «shmuel-(amora)» «rabbi-meir» r d False ↔ r ∧ d := by
  simp [test,«shmuel-(amora)»,«rabbi-meir»] at * <;> grind

theorem boundary (d f : Prop) :
    test «shmuel-(amora)» «rabbi-meir» False d f ∧ ¬test «shmuel-(amora)» «rabbi-meir» True d f ↔ ¬d ∨ ¬f := by
  simp [test,«shmuel-(amora)»,«rabbi-meir»] at * <;> grind

end Talmud.DemaiReinforcementBridge
