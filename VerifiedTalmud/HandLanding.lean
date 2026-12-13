import VerifiedTalmud.Catalog

namespace Talmud.HandLanding
open Catalog

/- SOURCE: Shabbat 5a:10–13.
MODELING: Contrast Abbahu's near-ground explanation with the account of Yohanan that even an unintended reception suffices. Consider the support requirement alone and measure heights in whole handbreadths. -/

def nearGround (p : Person) (height : Nat) := p=«rabbi-abahu» ∧ height<3

def hand (p : Person) (received : Prop) := p=«rabbi-yochanan-b-napacha» ∧ received

def specialCase (received : Prop) (intended : Prop) := received ∧ intended

theorem beyondBothNarrowAccounts (height : Nat) (received : Prop) (intended : Prop) : hand «rabbi-yochanan-b-napacha» received ∧ ¬nearGround «rabbi-abahu» height ∧ ¬specialCase received intended ↔ received ∧ ¬intended ∧ 3≤height := by
  unfold nearGround hand specialCase at *
  grind

theorem oneHandbreadthRise (height : Nat) (received : Prop) : received → (hand «rabbi-yochanan-b-napacha» received ∧ nearGround «rabbi-abahu» height ∧ ¬nearGround «rabbi-abahu» (height+1) ↔ height=2) := by
  unfold nearGround hand at *
  grind

end Talmud.HandLanding
