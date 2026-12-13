import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 15b:1-2. The reply to the attempted refutation of Rav Yehuda distinguishes a violation after benefit from permission beforehand.
MODEL: Let c be fulfillment of the relevant condition and b benefit already taken. Do not infer prior permission from a rule stated after the event. Test only the after-the-fact conditional report of violation z.
-/
namespace Talmud.ConditionalBenefitAfterFact
open Catalog

def test (v : Person) (c b z : Prop) := v=«rav-yehudah-b-yechezkel» ∧ ((c ∧ b → z))

theorem criterion (c b z : Prop) (q : test «rav-yehudah-b-yechezkel» c b z) (k : ¬z) :
    ¬c ∨ ¬b := by
  simp [test] at * <;> grind

theorem boundary (b z : Prop) :
    test «rav-yehudah-b-yechezkel» False b z ∧ ¬test «rav-yehudah-b-yechezkel» True b z ↔ b ∧ ¬z := by
  simp [test] at * <;> grind

end Talmud.ConditionalBenefitAfterFact
