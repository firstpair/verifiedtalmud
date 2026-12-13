import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 10:8:6. Rabbi Yoḥanan transmits the question whether an elder can act after his own marital power has lapsed.
MODEL: Represent the conflict over extending disqualification to vows about others. Test the remaining question rather than deciding it.
-/
namespace Talmud.ElderOrHusband
open Catalog

def test (v : Person) (o s e : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (o ∧ ¬s ∧ ¬e)

theorem criterion (o s : Prop) :
    test «rabbi-yochanan-b-napacha» o s False ∧ ¬test «rabbi-yochanan-b-napacha» o s True ↔ o ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (s e : Prop) :
    test «rabbi-yochanan-b-napacha» True s e ∧ ¬test «rabbi-yochanan-b-napacha» False s e ↔ ¬s ∧ ¬e := by
  simp [test] at * <;> grind

end Talmud.ElderOrHusband
