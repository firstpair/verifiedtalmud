import VerifiedTalmud.Catalog

namespace Talmud.FourRoadWidths
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 5:1:7.
MODELING: Jonathan’s four directions combined with Mana’s wider answer. Treat extremes as inclusive cubit bounds on each road. No inference on uniformity. -/

def roads (p : Person) (a : Nat) (b : Nat) (c : Nat) (d : Nat) := p=«rabbi-yonatan» ∧ 8≤a ∧ a≤16 ∧ 8≤b ∧ b≤16 ∧ 8≤c ∧ c≤16 ∧ 8≤d ∧ d≤16

theorem aggregateWidths (a : Nat) (b : Nat) (c : Nat) (d : Nat) : roads «rabbi-yonatan» a b c d → 32≤a+b+c+d ∧ a+b+c+d≤64 := by
  unfold roads at *
  grind

theorem sharedEndpoint (a : Nat) (b : Nat) (c : Nat) (d : Nat) : roads «rabbi-yonatan» a b c d → a≤8 → b≤8 → c≤8 → d≤8 → a=b ∧ b=c ∧ c=d ∧ a=8 := by
  unfold roads at *
  grind

end Talmud.FourRoadWidths
