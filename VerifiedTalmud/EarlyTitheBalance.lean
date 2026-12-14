import VerifiedTalmud.Catalog

namespace Talmud.EarlyTitheBalance
open Catalog

/- SOURCE: Beitzah 13b:4–6.
MODELING: Use integral units for Lakish's first tithe separated on the stalks. Charge a tenth of it, with no additional great teruma from it. -/

def rule (p : Person) (tithe : Nat) (levy : Nat) (left : Nat) (extra : Nat) := p=«rabbi-shimon-b-lakish» ∧ 10*levy=tithe ∧ extra=0 ∧ left+levy+extra=tithe

theorem retainedShare (tithe : Nat) (levy : Nat) (left : Nat) (extra : Nat) : rule «rabbi-shimon-b-lakish» tithe levy left extra → left=9*levy := by
  unfold rule at *
  grind

theorem marginalChange (tithe : Nat) (levy : Nat) (left : Nat) (extra : Nat) : rule «rabbi-shimon-b-lakish» tithe levy left extra → ∀ a b : Nat, rule «rabbi-shimon-b-lakish» (tithe+10) a b extra → b=left+9 ∧ a=levy+1 := by
  unfold rule at *
  grind

end Talmud.EarlyTitheBalance
