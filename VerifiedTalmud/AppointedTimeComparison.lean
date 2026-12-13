import VerifiedTalmud.Catalog

namespace Talmud.AppointedTimeComparison
open Catalog

/- SOURCE: Berakhot 62b:12.
MODELING: Compare the service endpoint and Yohanan's noon. Assume a common beginning and measure half-open intervals. The ordering of endpoints is a hypothesis. -/

def service (start : Nat) (serviceEnd : Nat) (now : Nat) := start≤now ∧ now<serviceEnd

def midday (p : Person) (start : Nat) (noon : Nat) (now : Nat) := p=«rabbi-yochanan-b-napacha» ∧ start≤now ∧ now<noon

theorem additionalInterval (start : Nat) (serviceEnd : Nat) (noon : Nat) (now : Nat) : start≤serviceEnd → serviceEnd≤noon → (¬(service start serviceEnd now ↔ midday «rabbi-yochanan-b-napacha» start noon now) ↔ serviceEnd≤now ∧ now<noon) := by
  unfold service midday at *
  grind

theorem recoveringEqualDeadlines (start : Nat) (serviceEnd : Nat) (noon : Nat) : start≤serviceEnd → start≤noon → (service start serviceEnd noon ↔ midday «rabbi-yochanan-b-napacha» start noon noon) → (service start serviceEnd serviceEnd ↔ midday «rabbi-yochanan-b-napacha» start noon serviceEnd) → serviceEnd=noon := by
  unfold service midday at *
  grind

end Talmud.AppointedTimeComparison
