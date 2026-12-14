import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 110b:8. Rabbi places the tribes in the world to come and Rabbi Yohanan invokes an invitation to return and finite anger.
MODEL: Separate the claim of actual participation from the rejection of permanent exclusion. Test the extra implication needed to turn an open possibility into fulfillment.
-/
namespace Talmud.TribalReturnArgument
open Catalog

def test (v : Person) (a o : Prop) := v=«rabi» ∧ a ∧ o ∨ v=«rabbi-yochanan-b-napacha» ∧ o

theorem criterion (a o : Prop) :
    test «rabbi-yochanan-b-napacha» a o ∧ ¬test «rabi» a o ↔ o ∧ ¬a := by
  simp [test,«rabi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a o : Prop) (h : test «rabbi-yochanan-b-napacha» a o) :
    test «rabi» a o ↔ (o → a) := by
  simp [test,«rabi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TribalReturnArgument
