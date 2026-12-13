import VerifiedTalmud.Catalog
/-! 85a:5–6. CASES The upper balcony alone has a partition and no joint eruv has been made. -/
namespace Talmud.BalconySeparation
open Catalog

def draw (reporter speaker : Person) (upper : Bool) (distance : Nat) :=
  reporter = «rav-huna» ∧ speaker = «rav» ∧ upper = true ∧ 4 ≤ distance

theorem neither (d : Nat) : (∀ b, ¬draw «rav-huna» «rav» b d) ↔ d < 4 := by
  constructor
  · intro h; simpa [draw] using h true
  · intro h b k; exact Nat.not_le.mpr h k.2.2.2

theorem separating (d : Nat) :
    (¬draw «rav-huna» «rav» true d ∧ draw «rav-huna» «rav» true (d+1)) ↔ d = 3 := by
  simp [draw]; omega

end Talmud.BalconySeparation
