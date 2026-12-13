import VerifiedTalmud.Catalog
/-! 118b:8. SOURCE Judah bar Yishmael cites the pomegranate. MODELING combine additive units with the qualifying protrusion, excluding the blossom. -/
namespace Talmud.FruitGuardThreshold
open Catalog

def reaches (witness : Person) (fruit tip _flower minimum : Nat) :=
  witness = «rebbi-yudan-b-rebbi-ismael» ∧ minimum ≤ fruit + tip

theorem marginal (f t b m : Nat) : reaches «rebbi-yudan-b-rebbi-ismael» f t b m ∧ ¬ reaches «rebbi-yudan-b-rebbi-ismael» f 0 b m ↔
    f < m ∧ m - f ≤ t := by
  simp [reaches]
  omega

theorem transfer (f t b k m : Nat) (h : k ≤ t) :
    reaches «rebbi-yudan-b-rebbi-ismael» f (t-k) (b+k) m ↔ m+k ≤ f+t := by
  simp [reaches]
  omega

theorem noSubstitution (f t b m : Nat) (h : f + t < m) :
    ¬ reaches «rebbi-yudan-b-rebbi-ismael» f t (b + m) m := fun x => (Nat.not_le_of_gt h) x.2

end Talmud.FruitGuardThreshold
