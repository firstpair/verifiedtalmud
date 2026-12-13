import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 10a:1-4. The Gemara explains why both reports of the dispute over cross-rite intention are needed.
MODEL: Encode each authority’s acceptance of the effect in the inner and outer cases. Consider incomplete-information countermodels without attributing them as opinions.
-/
namespace Talmud.CrossRiteIndependence
open Catalog

def test (v : Person) (inner outer : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ inner ∧ outer) ∨ (v=«rabbi-shimon-b-lakish» ∧ ¬inner ∧ ¬outer)

theorem criterion (i o : Prop) :
    ¬test «rabbi-yochanan-b-napacha» i o ∧ ¬test «rabbi-shimon-b-lakish» i o ↔ ¬(i ↔ o) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary :
    ¬test «rabbi-yochanan-b-napacha» True False ∧ ¬test «rabbi-shimon-b-lakish» True False ∧ test «rabbi-yochanan-b-napacha» True True ∧ test «rabbi-shimon-b-lakish» False False := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.CrossRiteIndependence
