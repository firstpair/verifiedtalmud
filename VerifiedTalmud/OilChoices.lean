import VerifiedTalmud.Catalog

namespace Talmud.OilChoices
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 2:2:1.
MODELING: Compare three Sabbath oil categories only. Treat Ishmael’s concern about itran as his only distinction within this comparison. The separate festival restriction is outside the test. -/

inductive Oil where | olive | itran | other deriving DecidableEq
def permitted (p : Option Person) (o : Oil) :=
  p=none ∨ (p=some «rabbi-yishmael-b-elisha» ∧ o≠.itran) ∨
  (p=some «rabbi-tarfon» ∧ o=.olive)

theorem nested (o : Oil) (h : permitted (some «rabbi-tarfon») o) :
    permitted (some «rabbi-yishmael-b-elisha») o ∧ permitted none o := by
  revert h
  unfold permitted
  cases o <;> decide

theorem middle (o : Oil) :
    (permitted (some «rabbi-yishmael-b-elisha») o ∧ ¬permitted (some «rabbi-tarfon») o)
      ↔ o=.other := by
  unfold permitted
  cases o <;> decide

theorem common (o : Oil) :
    (permitted (some «rabbi-tarfon») o ∧ permitted (some «rabbi-yishmael-b-elisha») o ∧
    permitted none o) ↔ o=.olive := by
  unfold permitted
  cases o <;> decide

end Talmud.OilChoices
