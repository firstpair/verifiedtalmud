import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 147b:9. Rav’s twenty-one days include Shavuot. The Gemara considers Shavuot at either endpoint.
MODEL: Set Shavuot at day twenty in a forty-one-day span. Test the calendar alternatives without any therapeutic assertion.
-/
namespace Talmud.DeyomsetDates
open Catalog

def test (v : Person) (first : Prop) [Decidable first] (day : Nat) := v=«rav» ∧ (if first then 20≤day ∧ day≤40 else day≤20)

theorem common (d : Nat) :
    (test «rav» True d ∧ test «rav» False d) ↔ d=20 := by
  simp [test] at * <;> omega

theorem mirror (a b : Nat) (h : a+b=40) :
    test «rav» True a ↔ test «rav» False b := by
  simp [test] at * <;> omega

end Talmud.DeyomsetDates
