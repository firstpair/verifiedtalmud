import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 112b:2-3. Rabbi Yohanan invokes the offering’s unacceptability while Resh Lakish invokes the owner’s continuing responsibility.
MODEL: Test the two stated grounds separately. The second uses the premise that responsibility implies owner property, not a general classification of all offerings.
-/
namespace Talmud.ConsecratedResponsibility
open Catalog

def test (v : Person) (u r o : Prop) := v=«rabbi-yochanan-b-napacha» ∧ u ∨ v=«rabbi-shimon-b-lakish» ∧ r ∧ o

theorem criterion (u r o : Prop) :
    test «rabbi-yochanan-b-napacha» u r o ∧ ¬test «rabbi-shimon-b-lakish» u r o ↔ u ∧ (¬r ∨ ¬o) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (u r o : Prop) (_h : test «rabbi-yochanan-b-napacha» u r o ∨ test «rabbi-shimon-b-lakish» u r o) :
    (test «rabbi-yochanan-b-napacha» u False o ∨ test «rabbi-shimon-b-lakish» u False o) ↔ test «rabbi-yochanan-b-napacha» u r o := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.ConsecratedResponsibility
