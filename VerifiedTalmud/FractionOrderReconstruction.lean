import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 103b:2-6. Rava objects to counting a tenth and a half as two tenths and Rav Nahman replies that the half was stated first.
MODEL: Count half-tenths after saying meal offering. A final half adds nothing on the objection, while a whole after a disregarded initial half adds another full tenth in the reply.
-/
namespace Talmud.FractionOrderReconstruction
open Catalog

def test (v : Person) (a b : Nat) := v=«rava» ∧ a=2 ∧ b=1 ∨ v=«rav-nachman-b-yaakov» ∧ a=1 ∧ b=2

theorem criterion (a b : Nat) (h : test «rava» a b ∨ test «rav-nachman-b-yaakov» a b) :
    a+b=3 ∧ (test «rava» a b ↔ test «rav-nachman-b-yaakov» b a) := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (a b : Nat) (h : test «rava» a b ∨ test «rav-nachman-b-yaakov» a b) :
    (2+2*(b/2)>a+b ↔ test «rav-nachman-b-yaakov» a b) ∧ (2+2*(b/2)<a+b ↔ test «rava» a b) := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.FractionOrderReconstruction
