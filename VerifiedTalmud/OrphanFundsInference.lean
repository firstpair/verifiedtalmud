import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 70a:2. Rav Anan reports a broad permission for orphan funds and Rav Nahman asks for the actual facts.
MODEL: Test whether a favorable incident supports an exception to the ordinary bar if it was already outside that bar. Neither the facts nor a final ruling are supplied on this side.
-/
namespace Talmud.OrphanFundsInference
open Catalog

def test (v w : Person) (p b e : Prop) := v=«rav-anan» ∧ w=«rav-nachman-b-yaakov» ∧ ((p → ¬b ∨ e))

theorem criterion (p b : Prop) :
    test «rav-anan» «rav-nachman-b-yaakov» p b True ∧ ¬test «rav-anan» «rav-nachman-b-yaakov» p b False ↔ p ∧ b := by
  simp [test,«rav-anan»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (b e : Prop) (q : test «rav-anan» «rav-nachman-b-yaakov» True b e) :
    test «rav-anan» «rav-nachman-b-yaakov» True b (¬e) ↔ ¬b := by
  simp [test,«rav-anan»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.OrphanFundsInference
