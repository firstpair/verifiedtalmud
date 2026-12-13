import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 13b:2-6. The Gemara explains why both an oral debt and the unseparated offering need to be taught.
MODEL: Code the two reports by enforceability against heirs. A third hypothesis distinguishes a Torah obligation from an oral debt.
-/
namespace Talmud.LienIndependence
open Catalog

def test (v : Person) (oral offering : Prop) := (oral ↔ v=«rabbi-yochanan-b-napacha») ∧ (offering ↔ v=«rabbi-yochanan-b-napacha»)

theorem mixed (o a : Prop) :
    (¬o ∧ a) ↔ (test «shmuel-(amora)» o False ∧ test «rabbi-yochanan-b-napacha» True a) := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem unique (o a : Prop) :
    ¬(test «shmuel-(amora)» o a ∨ test «rabbi-yochanan-b-napacha» o a) ↔ ¬(o ↔ a) := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.LienIndependence
