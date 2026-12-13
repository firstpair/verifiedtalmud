import VerifiedTalmud.Catalog

namespace Talmud.DoorwayJurisdiction
open Catalog

/- SOURCE: Shabbat 124a:2–4.
MODELING: Use Rabbi Yannai's explanation of the dispute over ordinary movement of the door bolt. Treat the lack of an eruv as the only barrier tested and compare assignment of the doorway to house or courtyard. -/

def modelRule (p : Person) (joined : Prop) (inside : Prop) (canCarry : Prop) := p=«rabbi-yannai» ∧ (canCarry ↔ joined ∨ ¬inside)

def yehoshua (p : Person) (inside : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ inside

def tarfon (p : Person) (inside : Prop) := p=«rabbi-tarfon» ∧ ¬inside

theorem unjoinedCourtyard (joined : Prop) (inside : Prop) (canCarry : Prop) : modelRule «rabbi-yannai» joined inside canCarry → ¬joined → (yehoshua «rabbi-yehoshua-b-hananyah» inside ↔ ¬canCarry) ∧ (tarfon «rabbi-tarfon» inside ↔ canCarry) := by
  unfold modelRule yehoshua tarfon at *
  grind

theorem effectOfJoining (inside : Prop) : modelRule «rabbi-yannai» True inside True ∧ modelRule «rabbi-yannai» False inside False ↔ yehoshua «rabbi-yehoshua-b-hananyah» inside := by
  unfold modelRule yehoshua at *
  grind

end Talmud.DoorwayJurisdiction
