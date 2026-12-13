import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 9:5:2. Rabbi Yohanan, Resh Lakish and Samuel identify distinct populations in the mixture case.
MODEL: Separate a human group containing innocents, a human group with differing judgment stages but no innocents, and an animal group. Only compare proposed settings, without drawing penal conclusions.
-/
namespace Talmud.MixedCaseInterpretations
open Catalog

def test (v : Person) (a i s : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬a ∧ i ∨ v=«rabbi-shimon-b-lakish» ∧ ¬a ∧ ¬i ∧ s ∨ v=«shmuel-(amora)» ∧ a

theorem criterion (a i s : Prop) :
    test «rabbi-yochanan-b-napacha» a i s ∨ test «rabbi-shimon-b-lakish» a i s ∨ test «shmuel-(amora)» a i s ↔ a ∨ i ∨ s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a i s : Prop) (q : test «rabbi-shimon-b-lakish» a i s) :
    ¬test «rabbi-yochanan-b-napacha» a i s ∧ ¬test «shmuel-(amora)» a i s ∧ test «rabbi-yochanan-b-napacha» a True s ∧ test «shmuel-(amora)» True i s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,«shmuel-(amora)»] at * <;> grind

end Talmud.MixedCaseInterpretations
