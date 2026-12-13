import VerifiedTalmud.Catalog

namespace Talmud.InheritedDesignation
open Catalog

/- SOURCE: Temurah 3a:13–17.
MODELING: The proposed harmonization agrees with Yehuda only on liability without an act. Track agreement across that issue and heirs’ capacity separately. -/

def shares (p : Person) (speech : Prop) (heir : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (speech ∧ ¬heir)

theorem criterion (speech : Prop) (heir : Prop) (h : speech) : ¬shares «rabbi-yehudah-b-ilai» speech heir ↔ heir := by
  unfold shares at *
  grind

theorem consequence (speech : Prop) (heir : Prop) : (shares «rabbi-yehudah-b-ilai» speech heir ∨ shares «rabbi-yehudah-b-ilai» speech (¬heir)) ↔ speech := by
  unfold shares at *
  grind

end Talmud.InheritedDesignation
