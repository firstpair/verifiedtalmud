import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 4b:5-7. Rav’s two enabling guilt offerings prompt an objection from an exception list. The answer points to atoning guilt offerings.
MODEL: Model the proposed editorial rule that whole categories are listed only for uniform invalidity.
-/
namespace Talmud.ExceptionList
open Catalog

def test (v : Person) (enabling atoning : Nat) := v=«rav» ∧ 0<enabling ∧ atoning=0

theorem omission (e a : Nat) (h : 0<e) :
    ¬test «rav» e a ↔ 0<a := by
  simp [test] at * <;> omega

theorem merge (e a f b : Nat) (h : e>0) (k : f>0) :
    test «rav» (e+f) (a+b) ↔ test «rav» e a ∧ test «rav» f b := by
  simp [test] at * <;> omega

end Talmud.ExceptionList
