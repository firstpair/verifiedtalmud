import VerifiedTalmud.Catalog

namespace Talmud.TiberiasSprinkling
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:3:8.
MODELING: Consider the later Tiberias case. Model conformity only for sprinkling oneself and receiving it from others, leaving towel transport apart. -/

def firstTest (others : Prop) := ¬others

def stricter (p : Person) (selfSprinkle : Prop) (others : Prop) := p=«rabbi-shimon-b-menasya» ∧ ¬others ∧ ¬selfSprinkle

theorem additionalBar (selfSprinkle : Prop) (others : Prop) : firstTest others ∧ ¬stricter «rabbi-shimon-b-menasya» selfSprinkle others ↔ selfSprinkle ∧ ¬others := by
  unfold firstTest stricter at *
  grind

theorem effectOfHelp (selfSprinkle : Prop) : (firstTest False ∧ stricter «rabbi-shimon-b-menasya» selfSprinkle False ∧ ¬stricter «rabbi-shimon-b-menasya» selfSprinkle True) ↔ ¬selfSprinkle := by
  unfold firstTest stricter at *
  grind

end Talmud.TiberiasSprinkling
