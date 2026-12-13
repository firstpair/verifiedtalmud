import VerifiedTalmud.Catalog

namespace Talmud.EarlyBetrothal
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:11:1.
MODELING: Compare the expressly stated betrothal exceptions only during the first three months. Exclude the separate question of marriage in Judea. -/

def judah (p : Person) (months : Nat) (previouslyMarried : Prop) := p=«rabbi-yehudah-b-ilai» ∧ months<3 ∧ previouslyMarried

def yose (p : Person) (months : Nat) (widow : Prop) := p=«rabbi-yose-b-chalafta» ∧ months<3 ∧ ¬widow

theorem formerlyMarriedWidow (months : Nat) (previouslyMarried : Prop) (widow : Prop) : judah «rabbi-yehudah-b-ilai» months previouslyMarried ∧ ¬yose «rabbi-yose-b-chalafta» months widow ↔ months<3 ∧ previouslyMarried ∧ widow := by
  unfold judah yose at *
  grind

theorem expiration (months : Nat) (previouslyMarried : Prop) (widow : Prop) : judah «rabbi-yehudah-b-ilai» months previouslyMarried → yose «rabbi-yose-b-chalafta» months widow → (¬judah «rabbi-yehudah-b-ilai» (months+1) previouslyMarried ∧ ¬yose «rabbi-yose-b-chalafta» (months+1) widow ↔ months=2) := by
  unfold judah yose at *
  grind

end Talmud.EarlyBetrothal
