import VerifiedTalmud.Catalog

namespace Talmud.BrotherConnection
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 1:5:3–4.
MODELING: Hiyya’s statement makes the brother relationship necessary for this co-wife restriction. Test the proposed independent categories without assuming sufficiency. -/

def brotherConnection (p : Person) (brother : Prop) (coWife : Prop) := p=«rabbi-chiyya» ∧ (coWife → brother)

theorem criterion (brother : Prop) (coWife : Prop) : brotherConnection «rabbi-chiyya» brother coWife ∧ ¬brotherConnection «rabbi-chiyya» coWife brother ↔ brother ∧ ¬coWife := by
  unfold brotherConnection at *
  grind

theorem consequence (brother : Prop) (coWife : Prop) (other : Prop) : brotherConnection «rabbi-chiyya» brother (coWife ∨ other) ↔ brotherConnection «rabbi-chiyya» brother coWife ∧ brotherConnection «rabbi-chiyya» brother other := by
  unfold brotherConnection at *
  grind

end Talmud.BrotherConnection
