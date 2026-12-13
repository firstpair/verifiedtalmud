import VerifiedTalmud.Catalog

namespace Talmud.PrayerEndCustoms
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 1:6:3.
MODELING: Compare the recognized initial periods after Sabbath and on the stated fast days using a common elapsed clock. Exclude the endpoint and avoid the disputed translation of the next day-name. -/

def sabbath (t : Nat) (sederEnd : Nat) := t<sederEnd

def fast (t : Nat) (fastEnd : Nat) := t<fastEnd

theorem unequalEndpoints (t : Nat) (sederEnd : Nat) (fastEnd : Nat) : fast t fastEnd ∧ ¬sabbath t sederEnd ↔ sederEnd≤t ∧ t<fastEnd := by
  unfold sabbath fast at *
  grind

theorem universalCoincidence (sederEnd : Nat) (fastEnd : Nat) : (∀ u, sabbath u sederEnd ↔ fast u fastEnd) → sederEnd=fastEnd := by
  unfold sabbath fast
  intro h
  have := h sederEnd
  have := h fastEnd
  grind

end Talmud.PrayerEndCustoms
