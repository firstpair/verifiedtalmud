import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 10:1:5. Rav Huna locates signatures between knots. Idi adds a restriction against a gap of two lines.
MODEL: Take consecutive knots on a line scale and a signature strictly between them. Combine only these two clauses, leaving the earlier two-line wording separate.
-/
namespace Talmud.KnotSignatureSpace
open Catalog

def test (v : Person) (left right endLine witness : Nat) := v=«rav-huna» ∧ left<witness ∧ witness<right ∧ endLine≤witness ∧ witness<endLine+2

theorem criterion (l r n : Nat) :
    (∃ w, test «rav-huna» l r n w) ↔ test «rav-huna» l r n n ∨ test «rav-huna» l r n (n+1) := by
  constructor
  · rintro ⟨w,h⟩
    simp [test] at * <;> omega
  · intro h
    rcases h with h | h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩

theorem boundary (l r n : Nat) :
    test «rav-huna» l r n n ∧ test «rav-huna» l r n (n+1) ↔ l<n ∧ n+1<r := by
  simp [test] at * <;> grind

end Talmud.KnotSignatureSpace
