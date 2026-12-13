import VerifiedTalmud.Catalog

namespace Talmud.SpecificWine
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:5:1.
MODELING: Model the reply to Judah about Tarfon’s eggs as a specific-meat case. Distinguish the reply from Judah’s restriction on broth under generic wording. The wine comparison is limited to a dish with detectable wine flavor. -/

def broth (p : Option Person) (specific taste : Prop) :=
  (specific ∧ taste) ∨ (¬specific ∧ p=some «rabbi-yehudah-b-ilai»)
def precedent (p : Person) (specific taste : Prop) :=
  p=«rabbi-tarfon» ∧ specific ∧ taste

theorem consistent (s t : Prop) (h : precedent «rabbi-tarfon» s t) :
    broth none s t ∧ broth (some «rabbi-yehudah-b-ilai») s t := by
  unfold precedent at h
  unfold broth
  grind

theorem distinction (s t : Prop) :
    (broth (some «rabbi-yehudah-b-ilai») s t ∧ ¬broth none s t) ↔ ¬s := by
  unfold broth
  grind

theorem insufficient (s t : Prop) (h : precedent «rabbi-tarfon» s t) :
    ¬(broth none s t → broth none False t) := by
  exact fun f => by simpa [broth] using f (consistent s t h).1

end Talmud.SpecificWine
