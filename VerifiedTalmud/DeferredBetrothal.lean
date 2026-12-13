import VerifiedTalmud.Catalog

namespace Talmud.DeferredBetrothal
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 1:1:14.
MODELING: Yudan’s dilemma. Contrast the two proposed start times for a transaction with power to perform the later act. No decision between them. -/

def early (p : Person) (drawing : Nat) (now : Nat) := p=«rabbi-yudan» ∧ drawing≤now

def late (eventTime : Nat) (now : Nat) := eventTime≤now

theorem separatingInterval (drawing : Nat) (eventTime : Nat) (now : Nat) : early «rabbi-yudan» drawing now ∧ ¬late eventTime now ↔ drawing≤now ∧ now<eventTime := by
  unfold early late at *
  grind

theorem afterPerformance (drawing : Nat) (eventTime : Nat) (now : Nat) : drawing≤eventTime → late eventTime now → early «rabbi-yudan» drawing now := by
  unfold early late at *
  grind

end Talmud.DeferredBetrothal
