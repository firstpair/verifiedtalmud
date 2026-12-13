import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:11:3. Rabban Yohanan ben Zakkai’s teaching in the shade of the Temple Hall supplies a second objection to a blanket benefit argument.
MODEL: Take the hall and grave as independently restricted objects. Model the proposal that all such shade is forbidden. Treat both cited uses as permitted for the objection.
-/
namespace Talmud.SanctuaryShadeObjection
open Catalog

def test (v : Person) (g h : Prop) := v=«rabban-yochanan-b-zakkai» ∧ (¬g ∧ ¬h)

theorem criterion (g h : Prop) :
    (¬test «rabban-yochanan-b-zakkai» g h ∧ test «rabban-yochanan-b-zakkai» g False) ↔ h ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (g h : Prop) (q : g) (p : h) :
    ¬test «rabban-yochanan-b-zakkai» g False ∧ ¬test «rabban-yochanan-b-zakkai» False h ∧ ¬test «rabban-yochanan-b-zakkai» g h := by
  simp [test] at * <;> grind

end Talmud.SanctuaryShadeObjection
