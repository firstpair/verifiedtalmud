import VerifiedTalmud.Catalog

namespace Talmud.ConsecrationTiming
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:5:4.
MODELING: In the timing question compare the two possible beginnings of sanctity for assessing an otherwise qualifying earlier use. Assume the status takes effect on the tested reading, leaving the underlying condition open. -/

def retro (declaration : Nat) (useTime : Nat) := declaration≤useTime

def future (useTime : Nat) (eventTime : Nat) := eventTime≤useTime

theorem disputedInterval (declaration : Nat) (useTime : Nat) (eventTime : Nat) : retro declaration useTime ∧ ¬future useTime eventTime ↔ declaration≤useTime ∧ useTime<eventTime := by
  unfold retro future at *
  grind

theorem noReverseDiscrepancy (declaration : Nat) (useTime : Nat) (eventTime : Nat) : declaration≤eventTime → (future useTime eventTime → retro declaration useTime) ∧ ((retro declaration useTime ↔ future useTime eventTime) ↔ useTime<declaration ∨ eventTime≤useTime) := by
  unfold retro future at *
  grind

end Talmud.ConsecrationTiming
