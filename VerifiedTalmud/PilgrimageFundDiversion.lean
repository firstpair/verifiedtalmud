import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 8a:19. Rav’s reported incident motivates the thirty-day restriction by diversion of travel funds.
MODEL: Keep the traveler’s budget, cost and fee fixed, assume the fee is actually paid from the fund. Test whether payment blocks a previously affordable pilgrimage.
-/
namespace Talmud.PilgrimageFundDiversion
open Catalog

def test (v : Person) (b c f : Nat) := v=«rav» ∧ (c≤b ∧ f≤b ∧ b-f<c)

theorem criterion (b c f : Nat) :
    test «rav» b c f ↔ c≤b ∧ f≤b ∧ b-c<f := by
  simp [test] at * <;> grind

theorem boundary (b c f x : Nat) (q : test «rav» b c f) :
    ¬test «rav» (b+x) c f ↔ c+f-b≤x := by
  simp [test] at * <;> grind

end Talmud.PilgrimageFundDiversion
