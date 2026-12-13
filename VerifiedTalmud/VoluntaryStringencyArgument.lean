import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 4:1:7. Rav infers the permissive practice from the voluntary stringency of Rabbi Yehoshua and Rabbi Akiva.
MODEL: Assume voluntary extra restraint excludes a binding demand and the rival readings exhaust the options.
-/
namespace Talmud.VoluntaryStringencyArgument
open Catalog

def test (v w z : Person) (s b p : Prop) := v=«rav» ∧ w=«rabbi-yehoshua-b-hananyah» ∧ z=«rabbi-akiva» ∧ (s → ¬b) ∧ (b ∨ p)

theorem criterion (s b p : Prop) (h : test «rav» «rabbi-yehoshua-b-hananyah» «rabbi-akiva» s b p) (q : s) :
    p ∧ ¬b := by
  simp [test,«rav»,«rabbi-yehoshua-b-hananyah»,«rabbi-akiva»] at * <;> grind

theorem boundary (s b : Prop) :
    test «rav» «rabbi-yehoshua-b-hananyah» «rabbi-akiva» s b False ↔ b ∧ ¬s := by
  simp [test,«rav»,«rabbi-yehoshua-b-hananyah»,«rabbi-akiva»] at * <;> grind

end Talmud.VoluntaryStringencyArgument
