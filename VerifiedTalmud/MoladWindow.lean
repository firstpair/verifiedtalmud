import VerifiedTalmud.Catalog

namespace Talmud.MoladWindow
open Catalog

/- SOURCE: Rosh Hashanah 20b:5–6.
MODELING: Model Ashi’s use of the reported visibility test for a positive sighting near sunset. Follow the Hebrew strict before-noon criterion with equality outside. Treat the rule as textual, without an astronomical claim. -/

def refuted (p : Person) (molad noon : Nat) (report : Prop) :=
 p=«rav-ashi» ∧ report ∧ ¬(molad<noon)

theorem cross (m n k : Nat) (r : Prop) : ¬refuted «rav-ashi» m n r ∧ refuted «rav-ashi» (m+k) n r ↔ r ∧ m<n ∧ n≤m+k := by
  unfold refuted at *
  grind

theorem translate (m n k : Nat) (r : Prop) : refuted «rav-ashi» (m+k) (n+k) r ↔ refuted «rav-ashi» m n r := by
  unfold refuted at *
  grind

end Talmud.MoladWindow
