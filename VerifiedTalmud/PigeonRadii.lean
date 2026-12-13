import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 83a:9-10. Abaye distinguishes satiation within fifty cubits from longer flight.
MODEL: Use the English eight-thousand-cubit conversion of thirty ris for the ordinary case. Exclude the later qualifications about intervening settlements.
-/
namespace Talmud.PigeonRadii
open Catalog

def test (v : Person) (d : Nat) (flight : Prop) [Decidable flight] := v=«abaye» ∧ (if flight then 8000 else 50)≤d

theorem zone (d : Nat) :
    (test «abaye» d False ∧ ¬test «abaye» d True) ↔ 50≤d ∧ d<8000 := by
  simp [test] at * <;> omega

theorem combined (a b : Nat) (_h : ¬test «abaye» a True) (_k : ¬test «abaye» b True) :
    test «abaye» (a+b) True ↔ 8000-a≤b := by
  simp [test] at * <;> omega

end Talmud.PigeonRadii
