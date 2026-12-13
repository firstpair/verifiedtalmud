import VerifiedTalmud.Catalog

namespace Talmud.ThirdEpisode
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:8:2.
MODELING: Separate the offering test in Judah bar Pazi’s attribution from undoing the count. Use the final two easy and one difficult example only as a forced-third branch. -/

def testRule (p : Person) (forced : Prop) (checkThird : Prop) (offering : Prop) := p=«rabbi-yehudah-b-pazi» ∧ checkThird ∧ (forced → ¬offering)

def exampleCase (forced : Prop) (undo : Prop) := forced ∧ undo

theorem distinctEffects (forced : Prop) (checkThird : Prop) (undo : Prop) (offering : Prop) : testRule «rabbi-yehudah-b-pazi» forced checkThird offering → exampleCase forced undo → ¬(undo → offering) := by
  unfold testRule exampleCase at *
  grind

theorem costOfCollapse (forced : Prop) (checkThird : Prop) (undo : Prop) (offering : Prop) : testRule «rabbi-yehudah-b-pazi» forced checkThird offering → (undo ↔ offering) → ¬exampleCase forced undo := by
  unfold testRule exampleCase at *
  grind

end Talmud.ThirdEpisode
