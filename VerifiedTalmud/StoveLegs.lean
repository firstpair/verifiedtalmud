import VerifiedTalmud.Catalog
/-! 138b:8. Restrict to the two reported cases of a stove losing one or two legs. Compare the baraita’s permission with Rav’s precaution. -/
namespace Talmud.StoveLegs
open Catalog

def permits (lost : Nat) := lost = 1
def precaution (who : Person) (lost : Nat) := who = «rav» ∧ lost ≥ 1

theorem difference (n : Nat) :
    permits n ∧ precaution «rav» n ↔ n = 1 := by
  simp [precaution, permits] <;> omega

theorem agreement (n : Nat) (h : n = 1 ∨ n = 2) :
    (¬ permits n ∧ precaution «rav» n) ↔ n = 2 := by
  rcases h with rfl | rfl <;> unfold permits precaution <;> decide

end Talmud.StoveLegs
