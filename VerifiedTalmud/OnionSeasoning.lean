import VerifiedTalmud.Catalog

namespace Talmud.OnionSeasoning
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 10:1:1.
MODELING: Use the whole onion in lentils and cut onion examples, keeping the outer skin exception out of scope. Distinguish Judah’s anchovy use solely for removing an unwanted quality from ordinary flavoring. Taste transfer is an input. -/

def blocked (p : Option Person) (lentils cut clean taste : Prop) :=
  taste ∧ (¬lentils ∨ cut) ∧ ¬(p=some «rabbi-yehudah-b-ilai» ∧ clean)

theorem exception (l c x t : Prop) (distinct : x → ¬l) :
    (blocked none l c x t ∧ ¬blocked (some «rabbi-yehudah-b-ilai») l c x t) ↔ x ∧ t := by
  unfold blocked
  grind

theorem cutting (l x t : Prop) :
    (blocked (some «rabbi-yehudah-b-ilai») l True x t ∧
    ¬blocked (some «rabbi-yehudah-b-ilai») l False x t) ↔ l ∧ t ∧ ¬x := by
  unfold blocked
  grind

theorem noTransfer (p : Option Person) (l c x : Prop) :
    ¬blocked p l c x False := by
  simp [blocked]

end Talmud.OnionSeasoning
