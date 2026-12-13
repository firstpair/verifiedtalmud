import VerifiedTalmud.Catalog

namespace Talmud.KinshipReports
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:6:4–5.
MODELING: Judah and Simeon report the two schools differently. The two cases are mother-in-law and wife’s sister. Follow שלא פסל in the Hebrew of paragraph 5, where the English drops the negation. -/

def disqualifies (report : Person) (shammaiSchool mother : Prop) :=
  (report=«rabbi-yehudah-b-ilai» ∧ (mother ∨ shammaiSchool)) ∨ (report=«shimon-bar-yochai» ∧ mother ∧ shammaiSchool)

theorem location (m : Prop) : (disqualifies «rabbi-yehudah-b-ilai» True m ∧ ¬disqualifies «rabbi-yehudah-b-ilai» False m) ↔ ¬(disqualifies «shimon-bar-yochai» True m ∧ ¬disqualifies «shimon-bar-yochai» False m) := by
  have h : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold disqualifies
  grind

theorem stable (s m : Prop) : (disqualifies «rabbi-yehudah-b-ilai» s m ↔ disqualifies «shimon-bar-yochai» s m) ↔ (s ↔ m) := by
  have h : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold disqualifies
  grind

end Talmud.KinshipReports
