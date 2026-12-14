import VerifiedTalmud.Catalog

namespace Talmud.OuterMonthMajorities
open Catalog

/- SOURCE: Yevamot 43a:12.
MODELING: Apply Elazar’s report from Hanina the Great as a pair of strict majorities with a complete intervening month. Lengths are parameters. No alternative day count is assumed. -/

def window (p : Person) (first : Nat) (last : Nat) (lengthA : Nat) (lengthC : Nat) := p=«rabbi-elazar-b-pedat» ∧ lengthA<2*first ∧ lengthC<2*last

theorem aggregateMinimum (first : Nat) (last : Nat) (middle : Nat) (lengthA : Nat) (lengthC : Nat) : window «rabbi-elazar-b-pedat» first last lengthA lengthC → lengthA+lengthC+2*middle+2≤2*(first+middle+last) := by
  unfold window at *
  grind

theorem poolingInsufficient  : window «rabbi-elazar-b-pedat» 16 16 30 30 ∧ ¬window «rabbi-elazar-b-pedat» 15 17 30 30 ∧ 16+16=15+17 := by
  unfold window at *
  grind

end Talmud.OuterMonthMajorities
