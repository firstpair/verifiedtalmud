import VerifiedTalmud.Catalog

namespace Talmud.RitualTimeline
open Catalog

/- SOURCE: Zevachim 104a:12–14.
MODELING: Test the proposed temporal objection under Elazar son of Shimon against the reply denying the assumed order. Use strict precedence with integer times. -/

def ritualTimeline (p : Person) (first : Nat) (discovery : Nat) (second : Nat) := p=«rabbi-elazar-b-shimon» ∧ (first<discovery ∧ discovery<second)

theorem criterion (first : Nat) (discovery : Nat) (second : Nat) (h : ritualTimeline «rabbi-elazar-b-shimon» first discovery second) : first+2≤second := by
  unfold ritualTimeline at *
  grind

theorem consequence (first : Nat) (second : Nat) : ritualTimeline «rabbi-elazar-b-shimon» first (first+1) second ↔ first+2≤second := by
  unfold ritualTimeline at *
  grind

end Talmud.RitualTimeline
