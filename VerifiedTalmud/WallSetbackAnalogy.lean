import VerifiedTalmud.Catalog

namespace Talmud.WallSetbackAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 7:1:3.
MODELING: Take Yose ben Abun's plough challenge as a test of the alleged inference from a setback to lateral movement. The competing loose-earth explanation is a candidate sufficient ground only. -/

def instanceCase (p : Person) (setback : Prop) (lateral : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ setback ∧ ¬lateral

def necessity (setback : Prop) (lateral : Prop) := setback → lateral

def soil (setback : Prop) (loosened : Prop) := loosened → setback

theorem groundsDistinguished (setback : Prop) (lateral : Prop) (loosened : Prop) : instanceCase «rebbi-yose-b-rebbu-abun» setback lateral → ¬necessity setback lateral ∧ soil setback loosened := by
  unfold instanceCase necessity soil at *
  grind

theorem alternativeMechanism (setback : Prop) (lateral : Prop) (loosened : Prop) : loosened → ¬lateral → soil setback loosened → instanceCase «rebbi-yose-b-rebbu-abun» setback lateral := by
  unfold instanceCase soil at *
  grind

end Talmud.WallSetbackAnalogy
