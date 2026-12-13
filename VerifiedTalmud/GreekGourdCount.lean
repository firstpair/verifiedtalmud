import VerifiedTalmud.Catalog

namespace Talmud.GreekGourdCount
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:8:7.
MODELING: Reconcile the two lists arithmetically. Jonah separates transmission from blocking. Bar Kappara omits two old topics, adding growing space and two distinct mixture cases. -/

def balance (p : Person) (split : Nat) (added : Nat) (removed : Nat) := p=«bar-kappara» ∧ 5+split+added=7+removed

theorem differenceInGrouping (split : Nat) (added : Nat) (removed : Nat) : balance «bar-kappara» split added removed → added=3 → removed=2 → split=1 := by
  unfold balance at *
  grind

theorem netNewTopics (split : Nat) (added : Nat) (removed : Nat) : split=1 → (balance «bar-kappara» split added removed ↔ added=removed+1) := by
  unfold balance at *
  grind

end Talmud.GreekGourdCount
