import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 9:1:2. Rabbi Haggai relates how the scholars each invited someone else to enter first and ended up entering intermittently.
MODEL: Model strict precedence requests between three visitors in a hypothetical cycle. The text gives no group size or exact requests. Avoid choosing between readings of the servant’s instruction.
-/
namespace Talmud.CourteousEntryOrder
open Catalog

def test (v : Person) (a b c : Nat) := v=«rabbi-haggai» ∧ (a<b ∧ b<c)

theorem criterion (a b c : Nat) (h : test «rabbi-haggai» a b c) :
    ¬test «rabbi-haggai» b c a ∧ a+2≤c := by
  simp [test] at * <;> grind

theorem boundary (a c : Nat) :
    (∃ b : Nat, test «rabbi-haggai» a b c) ↔ a+2≤c := by
  simp [test] <;> constructor
  · rintro ⟨b,h⟩
    omega
  · intro h
    exact ⟨a+1, by omega⟩

end Talmud.CourteousEntryOrder
