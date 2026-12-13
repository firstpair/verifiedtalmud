import VerifiedTalmud.Catalog

namespace Talmud.GiftRetention
open Catalog

/- SOURCE: Nedarim 38a:16.
MODELING: Model Yohanan’s report about Moses by an interval of forgetting ending when the gift arrives. Time is discrete. -/

def forgot (p : Person) (study : Nat) (gift : Nat) (day : Nat) := p=«moses» ∧ study≤day ∧ day<gift

theorem transition (study : Nat) (gift : Nat) (day : Nat) : forgot «moses» study gift day → (¬forgot «moses» study gift (day+1) ↔ gift=day+1) := by
  unfold forgot at *
  grind

theorem earlierLearning (study : Nat) (gift : Nat) (day : Nat) (earlier : Nat) : forgot «moses» study gift day → earlier≤day → ¬forgot «moses» study gift earlier → earlier<study := by
  unfold forgot at *
  grind

end Talmud.GiftRetention
