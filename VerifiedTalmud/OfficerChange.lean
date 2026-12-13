import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 86b:7. Rav Ḥisda contrasts earlier Levite officers with later Israelite appointments.
MODEL: Use disjoint categories as in this contrast, a common quota and no vacancies. The historical cause is not inferred.
-/
namespace Talmud.OfficerChange
open Catalog

def test (v : Person) (earlier : Prop) (levites others quota : Nat) := v=«rav-chisda» ∧ levites+others=quota ∧ ((earlier ∧ others=0) ∨ (¬earlier ∧ levites=0))

theorem overlap (l o q : Nat) :
    (test «rav-chisda» True l o q ∧ test «rav-chisda» False l o q) ↔ q=0 ∧ l=0 ∧ o=0 := by
  simp [test] at * <;> grind

theorem transition (a b q c d : Nat) (h : test «rav-chisda» True a b q) (k : test «rav-chisda» False c d q) :
    a-c=d-b ∧ a=d := by
  simp [test] at * <;> grind

end Talmud.OfficerChange
