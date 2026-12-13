import VerifiedTalmud.Catalog

namespace Talmud.PressBeam
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 4:5:1–2.
MODELING: Read the compact spelling לעזר with the translation’s Eliezer in this tannaitic parallel. Compare the beam and the lower millstone with the upper millstone under the two ordinary sales only. -/

def conveyed (p : Person) (beam lower upper : Prop) := p=Person.eliezer ∧ beam ∧ lower ∧ ¬upper
def plain (beam lower upper : Prop) := ¬beam ∧ lower ∧ upper

theorem shared (b l u : Prop) (h : conveyed Person.eliezer b l u ∨ plain b l u) : l ∧ (b ↔ ¬u) := by
  unfold conveyed plain at *
  grind

theorem change (b l u : Prop) (h : plain b l u) : ¬conveyed Person.eliezer (¬b) l u := by
  unfold conveyed plain at *
  grind

end Talmud.PressBeam
