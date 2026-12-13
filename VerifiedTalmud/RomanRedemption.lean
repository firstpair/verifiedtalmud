import VerifiedTalmud.Catalog

namespace Talmud.RomanRedemption
open Catalog

/- SOURCE: Gittin 58a:9–10.
MODELING: Track the order in the account of Rabbi Yehoshua and the child identified as Rabbi Yishmael. Time points refer to the pledge, ransom, departure if undertaken, and subsequent teaching. Do not order departure against teaching or quantify the narrative's short delay. -/

def oath (p : Person) (pledged : Nat) (redeemed : Nat) (left : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ pledged≤redeemed ∧ redeemed≤left

def teaching (p : Person) (redeemed : Nat) (ruled : Nat) := p=«rabbi-yishmael-b-elisha» ∧ redeemed≤ruled

theorem earlierInterval (pledged : Nat) (redeemed : Nat) (left : Nat) (ruled : Nat) (now : Nat) : oath «rabbi-yehoshua-b-hananyah» pledged redeemed left → teaching «rabbi-yishmael-b-elisha» redeemed ruled → now<redeemed → now<left ∧ now<ruled := by
  unfold oath teaching at *
  grind

theorem noOrderBetweenLaterEvents (pledged : Nat) (redeemed : Nat) (left : Nat) (ruled : Nat) : oath «rabbi-yehoshua-b-hananyah» pledged redeemed left → teaching «rabbi-yishmael-b-elisha» redeemed ruled → oath «rabbi-yehoshua-b-hananyah» pledged redeemed ruled ∧ teaching «rabbi-yishmael-b-elisha» redeemed left := by
  unfold oath teaching at *
  grind

end Talmud.RomanRedemption
