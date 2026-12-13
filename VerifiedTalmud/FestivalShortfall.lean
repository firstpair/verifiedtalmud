import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 90a:12-13. Rabbi Judah HaNasi includes lack of funds for further necessary purchases alongside food.
MODEL: Use additive budgets with no other resources. Test the financial ground for registration proceeds only.
-/
namespace Talmud.FestivalShortfall
open Catalog

def test (v : Person) (funds food other : Nat) := v=«rabi» ∧ funds<food+other

theorem gap (f a o : Nat) :
    (test «rabi» f a o ∧ a≤f) ↔ a≤f ∧ f-a<o := by
  simp [test] at * <;> omega

theorem repair (f a o k : Nat) :
    ¬test «rabi» (f+k) a o ↔ a+o-f≤k := by
  simp [test] at * <;> omega

end Talmud.FestivalShortfall
