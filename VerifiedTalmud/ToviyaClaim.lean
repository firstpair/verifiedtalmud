import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 85b:6-8. Rabbi Yoḥanan accepts the named claimant. The continuation considers the honorific and the testator’s familiarity.
MODEL: Test only the name filter for an otherwise unopposed Toviya, keeping competing priorities separate.
-/
namespace Talmud.ToviyaClaim
open Catalog

def test (v : Person) (titled familiar : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (¬titled ∨ familiar)

theorem sensitivity (t : Prop) :
    (test «rabbi-yochanan-b-napacha» t True ↔ test «rabbi-yochanan-b-napacha» t False) ↔ ¬t := by
  simp [test] at * <;> grind

theorem ambiguity (f : Prop) :
    test «rabbi-yochanan-b-napacha» False f ∧ test «rabbi-yochanan-b-napacha» True f ↔ f := by
  simp [test] at * <;> grind

end Talmud.ToviyaClaim
