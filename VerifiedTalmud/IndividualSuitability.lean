import VerifiedTalmud.Catalog

namespace Talmud.IndividualSuitability
open Catalog

/- SOURCE: Pesachim 78b:10–14.
MODELING: Use Natan’s explicit exemption of the second group after sprinkling. Compare aggregate capacity and the proposed withdrawal explanation for an eligible first group. -/

def exemption (p : Person) (sprinkled : Prop) := p=«rabbi-natan-habavli» ∧ sprinkled

def together (first : Nat) (second : Nat) (portions : Nat) := first+second≤portions

def withdrawal (second : Nat) (portions : Nat) := second≤portions

theorem additionalGround (first : Nat) (second : Nat) (portions : Nat) (sprinkled : Prop) : second>portions → sprinkled → exemption «rabbi-natan-habavli» sprinkled ∧ ¬withdrawal second portions ∧ ¬together first second portions := by
  unfold exemption together withdrawal at *
  grind

theorem minimumWithdrawal (first : Nat) (second : Nat) (portions : Nat) (sprinkled : Prop) : first≤portions → withdrawal second portions → ¬together first second portions → exemption «rabbi-natan-habavli» sprinkled → together (first-(first+second-portions)) second portions ∧ ¬together (first-(first+second-portions-1)) second portions := by
  unfold exemption together withdrawal at *
  grind

end Talmud.IndividualSuitability
