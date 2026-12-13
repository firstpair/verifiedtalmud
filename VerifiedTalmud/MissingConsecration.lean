import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 139a:13-16. The proposed defense of Reish Lakish limits outstanding responsibility to an unfulfilled altar obligation.
MODEL: Compare personal vows with designation of a specific lost object, assuming all other requirements satisfied.
-/
namespace Talmud.MissingConsecration
open Catalog

def test (v : Person) (personal altar : Prop) := personal ∧ (v=«rabbi-yochanan-b-napacha» ∨ altar)

theorem difference (p a : Prop) :
    test «rabbi-yochanan-b-napacha» p a ∧ ¬test «rabbi-shimon-b-lakish» p a ↔ p ∧ ¬a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem robust (p a : Prop) :
    (test «rabbi-yochanan-b-napacha» p a ↔ test «rabbi-shimon-b-lakish» p a) ↔ (p → a) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.MissingConsecration
