import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 3:1:2. Rabbi Ḥaggai distinguishes a snack and a meal because of avoidance. The reply discusses portions intended for return to unfinished dough.
MODEL: Compare gross removal with net permanent loss below a threshold, without treating the objection as a final ruling.
-/
namespace Talmud.DoughRemovalObjection
open Catalog

def test (v : Person) (stock taken back minimum : Nat) := v=«rabbi-haggai» ∧ back≤taken ∧ taken≤stock ∧ stock-taken+back<minimum

theorem criterion (s t m : Nat) (k : t≤s) :
    test «rabbi-haggai» s t 0 m ∧ ¬test «rabbi-haggai» s t t m ↔ s-t<m ∧ m≤s := by
  simp [test] at * <;> grind

theorem boundary (s t b m : Nat) (h : b≤t) (k : t≤s) :
    test «rabbi-haggai» s t b m ↔ test «rabbi-haggai» s (t-b) 0 m := by
  simp [test] at * <;> grind

end Talmud.DoughRemovalObjection
