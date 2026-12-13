import VerifiedTalmud.Catalog

namespace Talmud.HeaveTomorrow
open Catalog

/- SOURCE: Jerusalem Talmud Demai 7:4:5.
MODELING: Isaac son of Eleazar distinguishes permission to designate on Friday from designation on the Sabbath for the next day. Compare Yose's initial denial with the proposed retrospective reply about validity. -/

def isaac (p : Person) (eve : Prop) (sabbath : Prop) := p=«rabbi-yitzhak-b-elazar» ∧ eve ∧ ¬sabbath

def initial (p : Person) (eve : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ ¬eve

def retro (eve : Prop) (valid : Prop) := valid ∧ ¬eve

theorem efficacyAlone (eve : Prop) (sabbath : Prop) (valid : Prop) : initial «rebbi-yose-b-rebbu-abun» eve → valid → retro eve valid ∧ ¬isaac «rabbi-yitzhak-b-elazar» eve sabbath := by
  unfold isaac initial retro at *
  grind

theorem prescriptiveReading (eve : Prop) (sabbath : Prop) (valid : Prop) : ¬sabbath → valid → (valid → eve) → isaac «rabbi-yitzhak-b-elazar» eve sabbath ∧ ¬initial «rebbi-yose-b-rebbu-abun» eve := by
  unfold isaac initial at *
  grind

end Talmud.HeaveTomorrow
