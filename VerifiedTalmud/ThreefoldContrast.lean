import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 39a:8-9. Rabbi Nehemya’s liability for the remainder defeats a proposed contrast of three exemptions with three liabilities.
MODEL: Hold the compared axes fixed, with outside presentation occupying one of three positions. Other two positions remain open.
-/
namespace Talmud.ThreefoldContrast
open Catalog

def test (v : Person) (others exempt liable : Nat) := v=«rabbi-nehemiyah» ∧ others≤2 ∧ liable=1+others ∧ exempt+liable=3

theorem criterion (o e l : Nat) (h : test «rabbi-nehemiyah» o e l) :
    e≤2 ∧ ¬(e=3 ∧ l=0) := by
  simp [test] at * <;> grind

theorem boundary (o e l : Nat) (h : test «rabbi-nehemiyah» o e l) :
    (e>l ↔ o=0) ∧ e≠l := by
  simp [test] at * <;> grind

end Talmud.ThreefoldContrast
