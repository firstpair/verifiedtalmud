import VerifiedTalmud.Catalog

namespace Talmud.TissueAndAccompanyingBlood
open Catalog

/- SOURCE: Niddah 21a:4–6.
MODELING: Restrict to the first and third cases, with Yehuda's overriding view confined to the first. The intervening dissolving test is separate. -/

def usual (tissue : Prop) (fishlike : Prop) (blood : Prop) := (tissue ∨ fishlike) ∧ blood

def extended (p : Person) (tissue : Prop) (fishlike : Prop) (blood : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (tissue ∨ (fishlike ∧ blood))

theorem changeLocus (tissue : Prop) (fishlike : Prop) (blood : Prop) : extended «rabbi-yehudah-b-ilai» tissue fishlike blood ∧ ¬usual tissue fishlike blood ↔ tissue ∧ ¬blood := by
  unfold usual extended at *
  grind

theorem diagnosticContrast (tissue : Prop) (fishlike : Prop) (blood : Prop) : ¬(tissue ∧ fishlike) → ((extended «rabbi-yehudah-b-ilai» tissue fishlike blood ∧ usual tissue fishlike blood) → blood) ∧ (¬(usual tissue fishlike blood ↔ extended «rabbi-yehudah-b-ilai» tissue fishlike blood) → tissue ∧ ¬fishlike) := by
  unfold usual extended at *
  grind

end Talmud.TissueAndAccompanyingBlood
