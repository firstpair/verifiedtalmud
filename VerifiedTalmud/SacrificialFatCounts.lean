import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 4b:3-4. Rav Sheizevi explains Rabbi Yehuda’s three counts through two fat prohibitions and one sacred-food prohibition.
MODEL: Count distinct grounds in the cited case. Let j select the three-count reading, f the fat grounds and t the total. Keep one further ground fixed. The lower total is given, not a proposed assignment of its verse.
-/
namespace Talmud.SacrificialFatCounts
open Catalog

def test (v w : Person) (j : Prop) (f t : Nat) := v=«rav-sheizvi» ∧ w=«rabbi-yehudah-b-ilai» ∧ (t=f+1 ∧ (j → t=3) ∧ (¬j → t=2))

theorem criterion (j : Prop) (f t : Nat) (q : test «rav-sheizvi» «rabbi-yehudah-b-ilai» j f t) :
    (f=2 ↔ j) ∧ (f=1 ↔ ¬j) := by
  simp [test,«rav-sheizvi»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (f t x y : Nat) (q : test «rav-sheizvi» «rabbi-yehudah-b-ilai» True f t) (k : test «rav-sheizvi» «rabbi-yehudah-b-ilai» False x y) :
    f=y ∧ t-y=f-x ∧ t=y+1 := by
  simp [test,«rav-sheizvi»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.SacrificialFatCounts
