import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 36b:10. Rabbi Yehuda assigns two hundred even to one taken captive at ten, against assuming a reduction.
MODEL: Compare independent contracts at the stated rate with a hypothetical one-hundred rate. No general claim about contractual additions.
-/
namespace Talmud.CaptiveSettlement
open Catalog

def test (v : Person) (files total : Nat) := v=«rabbi-yehudah-b-ilai» ∧ total=200*files

theorem criterion (f t : Nat) (h : test «rabbi-yehudah-b-ilai» f t) :
    t-100*f=100*f ∧ (t=100*f ↔ f=0) := by
  simp [test] at * <;> grind

theorem boundary (f t g u : Nat) (h : test «rabbi-yehudah-b-ilai» f t) (k : test «rabbi-yehudah-b-ilai» g u) :
    u≥t+200 ↔ f<g := by
  simp [test] at * <;> grind

end Talmud.CaptiveSettlement
