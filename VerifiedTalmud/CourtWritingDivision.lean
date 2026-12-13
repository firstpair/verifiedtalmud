import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 6:7:2. Rav Hisda explains Rabbi Meir’s division of writing and signing by comparison with a court.
MODEL: Compare the quoted two and three appointee cases for delivery. Model the delegation route as others writing with the appointed court retaining its role in signature. No number of signatories is inferred.
-/
namespace Talmud.CourtWritingDivision
open Catalog

def test (v w : Person) (o s : Prop) (n : Nat) := v=«rav-chisda» ∧ w=«rabbi-meir» ∧ ((n=2 ∨ n=3) ∧ (o → n=3 ∧ s))

theorem criterion (o s : Prop) :
    test «rav-chisda» «rabbi-meir» o s 3 ∧ ¬test «rav-chisda» «rabbi-meir» o s 2 ↔ o ∧ s := by
  simp [test,«rav-chisda»,«rabbi-meir»] at * <;> grind

theorem boundary (n : Nat) (q : test «rav-chisda» «rabbi-meir» True True n) :
    ¬test «rav-chisda» «rabbi-meir» True False n ∧ test «rav-chisda» «rabbi-meir» False False (n-1) := by
  simp [test,«rav-chisda»,«rabbi-meir»] at * <;> grind

end Talmud.CourtWritingDivision
