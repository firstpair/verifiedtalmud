import VerifiedTalmud.Catalog

namespace Talmud.MessianicNameBranches
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:4:11.
MODELING: David here is the proposed name in both alternatives, with no identification of the person with a particular historical king. Treat coverage as an explicit premise. -/

def readings (living : Prop) (departed : Prop) (david : Prop) := (living → david) ∧ (departed → david)

theorem eliminationOfOrigin (living : Prop) (departed : Prop) (david : Prop) : readings living departed david → living ∨ departed → david := by
  unfold readings at *
  grind

theorem noConverseToTheNaming (david : Prop) : david → readings True False david ∧ readings False True david ∧ readings False False False := by
  unfold readings at *
  grind

end Talmud.MessianicNameBranches
