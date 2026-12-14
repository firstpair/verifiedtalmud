import VerifiedTalmud.Catalog

namespace Talmud.SpiceContribution
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 2:1:16.
MODELING: Compare only the proposed triggers of continued redemption in the ordinary dish with second-tithe spices. Treat measurable volume and discernible improvement as independent. -/

def volume (p : Person) (original : Nat) (final : Nat) := p=«rabbi-yochanan-b-napacha» ∧ original<final

def taste (p : Person) (tasty : Prop) := p=«rabbi-shimon-b-lakish» ∧ tasty

theorem separatingDishes (original : Nat) (final : Nat) (tasty : Prop) : ¬(volume «rabbi-yochanan-b-napacha» original final ↔ taste «rabbi-shimon-b-lakish» tasty) ↔ (original<final ∧ ¬tasty) ∨ (final≤original ∧ tasty) := by
  unfold volume taste at *
  grind

theorem amountNeeded (original : Nat) (final : Nat) (tasty : Prop) : taste «rabbi-shimon-b-lakish» tasty → ¬volume «rabbi-yochanan-b-napacha» original final → ∀ d : Nat, (volume «rabbi-yochanan-b-napacha» original (final+d) ∧ taste «rabbi-shimon-b-lakish» tasty ↔ original-final<d) := by
  unfold volume taste at *
  grind

end Talmud.SpiceContribution
