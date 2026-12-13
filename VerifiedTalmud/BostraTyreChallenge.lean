import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 6:1:19. Rabbi Yohanan’s comparison with Babylonia prompts an inference about purchasers, challenged by Tyre.
MODEL: Attribute the comparison only to him. Test the proposed extension from travel restriction to exemption, without settling geographic identification.
-/
namespace Talmud.BostraTyreChallenge
open Catalog

def test (v : Person) (c t o : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (c → t) ∧ (t → ¬o)

theorem criterion (c t o : Prop) (h : test «rabbi-yochanan-b-napacha» c t o) :
    (c → ¬o) ∧ (o → ¬c) := by
  simp [test] at * <;> grind

theorem boundary (c o : Prop) :
    ¬test «rabbi-yochanan-b-napacha» c True o ↔ o := by
  simp [test] at * <;> grind

end Talmud.BostraTyreChallenge
