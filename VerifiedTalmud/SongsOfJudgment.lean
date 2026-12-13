import VerifiedTalmud.Catalog

namespace Talmud.SongsOfJudgment
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:5:3.
MODELING: David’s two commitments in the psalmic reading, without making the alternatives exhaustive by definition. -/

def pledge (p : Person) (mercy : Prop) (judgment : Prop) (sing : Prop) := p=«king-david» ∧ (mercy → sing) ∧ (judgment → sing)

theorem unconditionalSong (mercy : Prop) (judgment : Prop) (sing : Prop) : pledge «king-david» mercy judgment sing → mercy ∨ judgment → sing := by
  unfold pledge at *
  grind

theorem silenceBoundary (mercy : Prop) (judgment : Prop) : pledge «king-david» mercy judgment False ↔ ¬mercy ∧ ¬judgment := by
  unfold pledge at *
  grind

end Talmud.SongsOfJudgment
