import VerifiedTalmud.Catalog

namespace Talmud.AcrossRites
open Catalog

/- SOURCE: Chullin 39a:9–11.
MODELING: Take the objection’s reading of Yosei in isolation. Ordinary and sacred denote whether intent can invalidate across rites. Immediate denotes an ordinary case where intent within the same rite matters. -/

def reading (p : Person) (ordinary : Prop) (sacred : Prop) := p=«rabbi-yose-b-chalafta» ∧ sacred ∧ ¬ordinary

def absolute (ordinary : Prop) (immediate : Prop) := ¬ordinary ∧ ¬immediate

theorem overbroadNegation (ordinary : Prop) (sacred : Prop) (immediate : Prop) : reading «rabbi-yose-b-chalafta» ordinary sacred → (¬absolute ordinary immediate ↔ immediate) := by
  unfold reading absolute at *
  grind

theorem limitOfACounterexample (immediate : Prop) : immediate → (¬absolute True immediate ∧ ¬absolute False immediate) ∧ reading «rabbi-yose-b-chalafta» False True ∧ ¬reading «rabbi-yose-b-chalafta» True True := by
  unfold reading absolute at *
  grind

end Talmud.AcrossRites
