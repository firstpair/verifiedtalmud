import VerifiedTalmud.Catalog

namespace Talmud.PriestsAsCongregation
open Catalog

/- SOURCE: Horayot 6a:13–14.
MODELING: Abaye infers a partnership exception from the priestly case. Yosef identifies an alternative communal ground. Separate evidence for this instance from a universal partnership rule. -/

def reply (p : Person) (priests : Prop) (congregation : Prop) := p=«rav-yosef-b-chiyya» ∧ (priests → congregation)

def communal (congregation : Prop) (exception : Prop) := congregation → exception

def broader (p : Person) (partners : Prop) (exception : Prop) := p=abaye ∧ (partners → exception)

theorem whyTheExampleAgrees (priests : Prop) (congregation : Prop) (partners : Prop) (exception : Prop) : reply «rav-yosef-b-chiyya» priests congregation → communal congregation exception → priests → exception ∧ broader abaye partners exception := by
  unfold reply communal broader at *
  grind

theorem aDistinguishingWitness (priests : Prop) (congregation : Prop) (partners : Prop) (exception : Prop) : ¬priests → ¬congregation → partners → ¬exception → reply «rav-yosef-b-chiyya» priests congregation ∧ communal congregation exception ∧ ¬broader abaye partners exception := by
  unfold reply communal broader at *
  grind

end Talmud.PriestsAsCongregation
