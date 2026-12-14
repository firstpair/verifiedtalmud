import VerifiedTalmud.Catalog

namespace Talmud.SabbathMourningActs
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:5:19.
MODELING: Compare the reported obligations only. Treat reshut as outside the obligatory list and make no inference about practical permission. -/

def full (p : Person) (head : Prop) (tear : Prop) (couch : Prop) := p=«shmuel-(amora)» ∧ head ∧ tear ∧ couch

def shortList (p : Person) (tear : Prop) (couch : Prop) := p=rav ∧ tear ∧ couch

theorem commonDuties (head : Prop) (tear : Prop) (couch : Prop) : full «shmuel-(amora)» head tear couch → shortList rav tear couch := by
  unfold full shortList at *
  grind

theorem separatingObservance (head : Prop) (tear : Prop) (couch : Prop) : shortList rav tear couch ∧ ¬full «shmuel-(amora)» head tear couch ↔ ¬head ∧ tear ∧ couch := by
  unfold full shortList at *
  grind

end Talmud.SabbathMourningActs
