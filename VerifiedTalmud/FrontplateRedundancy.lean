import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 77b:15-17. The Gemara challenges the proposed frontplate resolution by asking whose ruling requires explicit mention of impurity.
MODEL: Eliezer accepts even absence. On the proposed reading Yehoshua needs presence and satisfaction for impurity. Compare that hypothesis with explicit disqualification.
-/
namespace Talmud.FrontplateRedundancy
open Catalog

def test (v : Person) (p i c : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∨ v=«rabbi-yehoshua-b-hananyah» ∧ p ∧ (i → c)

theorem criterion (p c : Prop) :
    test «rabbi-eliezer-b-hyrcanus» p True c ∧ ¬test «rabbi-yehoshua-b-hananyah» p True c ↔ ¬p ∨ ¬c := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (i c : Prop) :
    ¬test «rabbi-yehoshua-b-hananyah» True i c ↔ i ∧ ¬c := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.FrontplateRedundancy
