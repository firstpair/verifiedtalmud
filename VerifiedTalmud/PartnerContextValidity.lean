import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 1:1:5. Rabbi Yishmael son of Rabbi Yohanan ben Beroka distinguishes arrangements among the specified participants from those with outsiders.
MODEL: Let o mark outside participation and y the distinguishing view against the blanket refusal. Record the validity t of the cited betrothal only, without exporting it to heave.
-/
namespace Talmud.PartnerContextValidity
open Catalog

def test (v : Person) (o y t : Prop) := v=«rabbi-yishmael-b-yohanan-b-berokah» ∧ ((y ∧ o → t) ∧ (¬y ∨ ¬o → ¬t))

theorem criterion (o t : Prop) :
    test «rabbi-yishmael-b-yohanan-b-berokah» o True t ∧ test «rabbi-yishmael-b-yohanan-b-berokah» o False t ↔ ¬o ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (y t : Prop) :
    test «rabbi-yishmael-b-yohanan-b-berokah» True y t ∧ ¬test «rabbi-yishmael-b-yohanan-b-berokah» False y t ↔ y ∧ t := by
  simp [test] at * <;> grind

end Talmud.PartnerContextValidity
