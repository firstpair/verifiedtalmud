import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 26b:7-8. Rav Naḥman transmits Rabbah bar Avuha’s attribution of every available service to Meir. The Sages exclude afternoon and closing services.
MODEL: Keep morning and afternoon fixed and vary presence of additional and closing services independently to test the counting argument.
-/
namespace Talmud.FastPrayerTotals
open Catalog

def test (v : Person) (sages : Prop) (extra closing count : Nat) := v=«rabbi-meir» ∧ extra≤1 ∧ closing≤1 ∧ (sages ∧ count=1+extra ∨ ¬sages ∧ count=2+extra+closing)

theorem criterion (e c a b : Nat) (_h : test «rabbi-meir» False e c a) (_k : test «rabbi-meir» True e c b) :
    a=b+2 ↔ c=1 := by
  simp [test] at * <;> grind

theorem boundary (e c a : Nat) :
    test «rabbi-meir» False e c a ∧ a=4 ↔ e=1 ∧ c=1 ∧ a=4 := by
  simp [test] at * <;> grind

end Talmud.FastPrayerTotals
