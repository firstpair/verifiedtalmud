import VerifiedTalmud.Catalog

namespace Talmud.WineDirection
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 1:1:5.
MODELING: Restrict to transfers across the wine and vinegar pair. Only the father’s report supplies retrospective validity here. This concerns terumah, with no inference about kilayim. -/

def initial (p : Person) (wineFirst : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ wineFirst
def stands (reporter authority : Person) (first : Prop) :=
  reporter = «rabbi-yishmael-b-yose» ∧
  (initial authority first ∨ (authority = «rabbi-yose-b-chalafta» ∧ ¬first))

theorem gap (w : Prop) :
    (stands «rabbi-yishmael-b-yose» «rabbi-yose-b-chalafta» w ∧
    ¬initial «rabbi-yose-b-chalafta» w) ↔ ¬w := by
  unfold stands initial
  grind

theorem agreement (w : Prop) :
    (initial «rabbi-yose-b-chalafta» w ↔ initial rabi w) ↔ ¬w := by
  have h : rabi ≠ «rabbi-yose-b-chalafta» := by decide
  unfold initial
  grind

end Talmud.WineDirection
