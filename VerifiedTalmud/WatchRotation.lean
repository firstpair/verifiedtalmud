import VerifiedTalmud.Catalog

namespace Talmud.WatchRotation
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 9:10:1–2.
MODELING: Hizqiah locates the dispute in two watches. Test successive weekly turns in order and compare the rival one-week account without assigning the latter to a particular Yose. -/

def twoWeeks (p : Person) (first : Nat) (second : Nat) := p=«rabbi-hizkiyah» ∧ (first+1=second)

theorem criterion (first : Nat) (second : Nat) (k : Nat) : twoWeeks «rabbi-hizkiyah» (first+k) (second+k) ↔ twoWeeks «rabbi-hizkiyah» first second := by
  unfold twoWeeks at *
  grind

theorem consequence (first : Nat) (second : Nat) (h : first≤second ∧ second≤first+1) : ¬twoWeeks «rabbi-hizkiyah» first second ↔ first=second := by
  unfold twoWeeks at *
  grind

end Talmud.WatchRotation
