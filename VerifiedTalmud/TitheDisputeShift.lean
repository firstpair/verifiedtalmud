import VerifiedTalmud.Catalog

namespace Talmud.TitheDisputeShift
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 3:3:1.
MODELING: House affiliation is a Boolean, true for the House of Shammai. Record the report about the schools, not the founders. -/

def earlier (shammai finished : Bool) := shammai || finished
def report (via source : Person) (shammai finished : Bool) :=
  via = «rabbi-shimon-b-yehudah» ∧ source = «rabbi-yose-b-chalafta» ∧
  shammai = true ∧ finished = true

theorem shifted (s f : Bool) :
    (earlier s f = true ∧ ¬ report «rabbi-shimon-b-yehudah» «rabbi-yose-b-chalafta» s f) ↔
      s ≠ f := by
  cases s <;> cases f <;> simp [earlier, report]

theorem dispute (f : Bool) :
    (report «rabbi-shimon-b-yehudah» «rabbi-yose-b-chalafta» true f ↔
      report «rabbi-shimon-b-yehudah» «rabbi-yose-b-chalafta» false f) ↔
    earlier true f ≠ earlier false f := by
  cases f <;> simp [earlier, report]

end Talmud.TitheDisputeShift
