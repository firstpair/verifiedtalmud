import VerifiedTalmud.Catalog

namespace Talmud.EnclosureAnalogy
open Catalog

/- SOURCE: Eruvin 22a:12–13.
MODELING: Rabbi Yehuda's distinction blocks importing the large enclosure permission into the case of posts. Compare sufficiency conditions only. -/

def wallRule (p : Person) (wall : Prop) (allowed : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (wall → allowed)

def extended (wall : Prop) (posts : Prop) (allowed : Prop) := (wall ∨ posts) → allowed

theorem strictExtension (wall : Prop) (posts : Prop) (allowed : Prop) : extended wall posts allowed → wallRule «rabbi-yehudah-b-ilai» wall allowed := by
  unfold wallRule extended at *
  grind

theorem whatTheConcessionLeavesOpen (wall : Prop) (posts : Prop) (allowed : Prop) : wallRule «rabbi-yehudah-b-ilai» wall allowed ∧ ¬extended wall posts allowed ↔ posts ∧ ¬wall ∧ ¬allowed := by
  unfold wallRule extended at *
  grind

end Talmud.EnclosureAnalogy
