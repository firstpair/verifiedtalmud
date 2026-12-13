import VerifiedTalmud.Catalog

namespace Talmud.UnfinishedReturn
open Catalog

/- SOURCE: Jerusalem Talmud Challah 1:5:4.
MODELING: Test the proposed analogy to Zeira’s reported unfinished-product case. Returning means destined for unfinished processing, not physical movement alone. -/

def analogy (p : Person) (returning : Prop) (liable : Prop) := p=«rav-zera» ∧ (returning → ¬liable)

def sizeRule (full : Prop) (liable : Prop) := full → liable

theorem conflictCase (full : Prop) (returning : Prop) (liable : Prop) : analogy «rav-zera» returning liable → returning → full → ¬sizeRule full liable := by
  unfold analogy sizeRule at *
  grind

theorem necessaryDistinction (full : Prop) (returning : Prop) (liable : Prop) : full → sizeRule full liable → analogy «rav-zera» returning liable → ¬returning := by
  unfold analogy sizeRule at *
  grind

end Talmud.UnfinishedReturn
