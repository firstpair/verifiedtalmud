import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 65b:5-7. Naḥman reads eating literally and Ashi euphemistically. The objection from daytime receives a dark-house reply.
MODEL: Compare availability of the readings against this single objection. Do not infer a general rule of conduct.
-/
namespace Talmud.SabbathMealReading
open Catalog

def test (v : Person) (day dark : Prop) := v=«rav-nachman-b-yaakov» ∨ v=«rav-ashi» ∧ (day → dark)

theorem criterion (d k : Prop) :
    test «rav-nachman-b-yaakov» d k ∧ ¬test «rav-ashi» d k ↔ d ∧ ¬k := by
  simp [test,«rav-nachman-b-yaakov»,«rav-ashi»] at * <;> grind

theorem boundary (d : Prop) :
    test «rav-ashi» d True ∧ ¬test «rav-ashi» d False ↔ d := by
  simp [test,«rav-nachman-b-yaakov»,«rav-ashi»] at * <;> grind

end Talmud.SabbathMealReading
