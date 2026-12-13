import VerifiedTalmud.Catalog

namespace Talmud.FastPrayerCount
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:3:10–11.
MODELING: Test Yose's objection to an additional blessing using the cited eighteen. Rav's requirement of mention need not itself settle placement. No unrelated changes in count. -/

def requirement (p : Person) (mention : Prop) := p=rav ∧ mention

def account (ordinary : Nat) (total : Nat) (inserted : Prop) := (inserted → total=ordinary+1) ∧ (¬inserted → total=ordinary)

theorem countConstraint (ordinary : Nat) (total : Nat) (inserted : Prop) (mention : Prop) : requirement rav mention → account ordinary total inserted → ordinary=18 → total=18 → mention ∧ ¬inserted := by
  unfold requirement account at *
  grind

theorem placementUnresolvedByMention (ordinary : Nat) (mention : Prop) : requirement rav mention → account ordinary ordinary False ∧ account ordinary (ordinary+1) True := by
  unfold requirement account at *
  grind

end Talmud.FastPrayerCount
