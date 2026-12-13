import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 15:3:3. Hillel the Elder consults the Alexandrian contracts and finds marriage expressed conditionally upon entry into the house.
MODEL: Contrast immediate force with the conditional reading in the presence of an otherwise effective agreement.
-/
namespace Talmud.AlexandrianEntryCondition
open Catalog

def test (v : Person) (a c e : Prop) := v=«hillel» ∧ (a ∧ (c → e))

theorem criterion (a e : Prop) :
    test «hillel» a False e ∧ ¬test «hillel» a True e ↔ a ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    test «hillel» a c True ∧ ¬test «hillel» a c False ↔ a ∧ c := by
  simp [test] at * <;> grind

end Talmud.AlexandrianEntryCondition
