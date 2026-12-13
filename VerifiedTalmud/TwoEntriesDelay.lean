import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 6:1:3. The discussion compares entry under Joshua with return under Ezra, distinguishing seven years plus seven from immediate obligation.
MODEL: Measure whole elapsed years after entry. Restrict the latter case to property acquired at entry.
-/
namespace Talmud.TwoEntriesDelay
open Catalog

def test (v : Person) (entered now : Nat) := (v=«joshua» ∧ entered+7+7≤now) ∨ (v=«ezra» ∧ entered≤now)

theorem criterion (e n : Nat) :
    test «ezra» e n ∧ ¬test «joshua» e n ↔ e≤n ∧ n<e+14 := by
  simp [test,«joshua»,«ezra»] at * <;> grind

theorem boundary (e n k : Nat) (h : test «ezra» e n) (_x : ¬test «joshua» e n) :
    test «joshua» e (n+k) ↔ 14-(n-e)≤k := by
  simp [test,«joshua»,«ezra»] at * <;> grind

end Talmud.TwoEntriesDelay
