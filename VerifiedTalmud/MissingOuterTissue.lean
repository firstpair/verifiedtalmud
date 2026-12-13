import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 47b:11-13. Ulla reports Rabbi Yohanan’s allowance for internal loss and the reply distinguishes an external deficit from an ordinary perforation.
MODEL: For the reading invoking Rabbi Shimon compare a perforation reaching the bronchial system with external loss sufficient even without that depth. The internal-only case is excluded from the external ground.
-/
namespace Talmud.MissingOuterTissue
open Catalog

def test (v w : Person) (p d e x : Prop) := v=«ulla» ∧ w=«rabbi-yochanan-b-napacha» ∧ (p ∧ (d ∨ e ∧ ¬x))

theorem criterion (p d e : Prop) :
    test «ulla» «rabbi-yochanan-b-napacha» p d e False ∧ ¬test «ulla» «rabbi-yochanan-b-napacha» p d e True ↔ p ∧ ¬d ∧ e := by
  simp [test,«ulla»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p e x : Prop) :
    test «ulla» «rabbi-yochanan-b-napacha» p True e x ∧ ¬test «ulla» «rabbi-yochanan-b-napacha» p False e x ↔ p ∧ (¬e ∨ x) := by
  simp [test,«ulla»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.MissingOuterTissue
