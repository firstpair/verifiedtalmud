import VerifiedTalmud.Catalog

namespace Talmud.GuestSuspicion
open Catalog

/- SOURCE: Jerusalem Talmud Demai 7:1:6–7.
MODELING: Zeira invokes the host's desire to satisfy guests. The reply explains concealment by reluctance to be suspected. Assume discretion is needed only to satisfy that separate concern. -/

def permission (p : Person) (hostWilling : Prop) := p=«rav-zera» ∧ hostWilling

def compatible (hostWilling : Prop) (dislikesSuspicion : Prop) (discreet : Prop) := hostWilling ∧ (dislikesSuspicion → discreet)

theorem whyConcealmentMatters (hostWilling : Prop) (dislikesSuspicion : Prop) (discreet : Prop) : permission «rav-zera» hostWilling ∧ ¬compatible hostWilling dislikesSuspicion discreet ↔ hostWilling ∧ dislikesSuspicion ∧ ¬discreet := by
  unfold permission compatible at *
  grind

theorem noNegativeInference (hostWilling : Prop) : compatible hostWilling True True ∧ compatible hostWilling False True ↔ permission «rav-zera» hostWilling := by
  unfold permission compatible at *
  grind

end Talmud.GuestSuspicion
