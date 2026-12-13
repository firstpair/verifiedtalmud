import VerifiedTalmud.Catalog

namespace Talmud.HolidayRededication
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:3:4.
MODELING: Test the Caesarean attributions against the proposed need for dedication anew. Isolate this objection alone and leave later qualifications open. -/

def permit (p : Person) (feast : Prop) (allowed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (feast → allowed)

def restricts (p : Person) (feast : Prop) (allowed : Prop) := p=«rabbi-shimon-b-lakish» ∧ (feast → ¬allowed)

def fits (requiresNew : Prop) (allowed : Prop) := requiresNew → allowed

theorem pressureOnTheory (feast : Prop) (requiresNew : Prop) (allowed : Prop) : restricts «rabbi-shimon-b-lakish» feast allowed → feast → fits requiresNew allowed → ¬requiresNew := by
  unfold restricts fits at *
  grind

theorem asymmetricObjection (feast : Prop) (requiresNew : Prop) (allowed : Prop) : feast → requiresNew → (permit «rabbi-yochanan-b-napacha» feast allowed → fits requiresNew allowed) ∧ (restricts «rabbi-shimon-b-lakish» feast allowed → ¬fits requiresNew allowed) := by
  unfold permit restricts fits at *
  grind

end Talmud.HolidayRededication
