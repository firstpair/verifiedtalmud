import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 49b:19. Rabbi Yoḥanan bars deriving from an already derived rule in the sacred domain.
MODEL: Limit to the juxtaposition and verbal analogy sequence identified here. Test this one restriction alone.
-/
namespace Talmud.LearningChain
open Catalog

def test (v : Person) (sacred derived : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬(sacred ∧ derived)

theorem difference (d : Prop) :
    ¬(test «rabbi-yochanan-b-napacha» True d ↔ test «rabbi-yochanan-b-napacha» False d) ↔ d := by
  simp [test] at * <;> grind

theorem chain (s a b : Prop) :
    (test «rabbi-yochanan-b-napacha» s a ∧ test «rabbi-yochanan-b-napacha» s b) ↔ test «rabbi-yochanan-b-napacha» s (a ∨ b) := by
  simp [test] at * <;> grind

end Talmud.LearningChain
