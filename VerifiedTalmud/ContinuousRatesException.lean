import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 5:6:2. Yoḥanan permits reliance on the quoted market rate. Abun bar Ḥiyya proposes that Resh Lakish may concede the continuous Sepphoris case.
MODEL: Keep the proposed exception conditional and test only the opening opposition before the different explanations of the transaction.
-/
namespace Talmud.ContinuousRatesException
open Catalog

def test (v : Person) (adoptException continuous : Prop) := v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish» ∧ adoptException ∧ continuous

theorem criterion (c : Prop) :
    (test «rabbi-yochanan-b-napacha» True c ↔ test «rabbi-shimon-b-lakish» True c) ∧ ¬test «rabbi-shimon-b-lakish» False c ↔ c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (c : Prop) :
    (∀ e : Prop, test «rabbi-yochanan-b-napacha» e c ∧ ¬test «rabbi-shimon-b-lakish» e c) ↔ ¬c := by
  constructor
  · intro h
    simpa [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] using h True
  · intro h e
    simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,h]

end Talmud.ContinuousRatesException
