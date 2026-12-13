import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 59b:2-3. Rabbi Meir treats the golden city as a burden and Rabbi Eliezer permits the ornament while the Sages fear display.
MODEL: Represent permission and liability as separate coordinates. The comparison case c selects the anonymous ban without liability.
-/
namespace Talmud.GoldenCityDispositions
open Catalog

def test (v : Person) (c p : Prop) (l : Nat) := (c ∧ ¬p ∧ l=0) ∨ (¬c ∧ (v=«rabbi-meir» ∧ ¬p ∧ l=1 ∨ v=«rabbi-eliezer-b-hyrcanus» ∧ p ∧ l=0))

theorem criterion (p : Prop) (l : Nat) (h : test «rabbi-meir» False p l ∨ test «rabbi-eliezer-b-hyrcanus» False p l) :
    (p ↔ l=0) ∧ ¬test «rabbi-meir» True p l := by
  simp [test,«rabbi-meir»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (p : Prop) (l : Nat) :
    (test «rabbi-meir» True p l ↔ test «rabbi-meir» False p 1 ∧ test «rabbi-eliezer-b-hyrcanus» False True l) := by
  simp [test,«rabbi-meir»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.GoldenCityDispositions
