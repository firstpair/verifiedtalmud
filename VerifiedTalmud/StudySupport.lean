import VerifiedTalmud.Catalog

namespace Talmud.StudySupport
open Catalog

/- SOURCE: Berakhot 17a:14.
MODELING: Hiyya’s answer as an inventory of three practices, comparing coverage of both forms of support with a single form. No claim that all are necessary for merit. -/

def family (p : Person) (children : Prop) (spouse : Prop) (waits : Prop) := p=«rabbi-chiyya» ∧ children ∧ spouse ∧ waits

def partner (spouse : Prop) (waits : Prop) := spouse ∧ waits

theorem additionalSupport (children : Prop) (spouse : Prop) (waits : Prop) : partner spouse waits → (family «rabbi-chiyya» children spouse waits ↔ children) := by
  unfold family partner at *
  grind

theorem sendingAloneInsufficient (children : Prop) (spouse : Prop) (waits : Prop) : children → spouse → (¬family «rabbi-chiyya» children spouse waits ↔ ¬waits) := by
  unfold family at *
  grind

end Talmud.StudySupport
