import VerifiedTalmud.Catalog

namespace Talmud.SaplingIntent
open Catalog

/- SOURCE: Gittin 54b:3–5.
MODELING: For one forbidden sapling distinguish intentional gathering from intentional planting. Use Yose’s emphasized ratio of at least two hundred permissible units per forbidden unit. Assume the conditions for the planting presumption. -/

def allowed (p : Person) (intent : Prop) (good bad : Nat) :=
 0<bad ∧ 200*bad≤good ∧ (p=«rabbi-yose-b-chalafta» ∨ ¬intent)

theorem gap (i : Prop) (g b : Nat) (h : 0<b) : allowed «rabbi-yose-b-chalafta» i g b ∧ ¬(¬i ∧ 200*b≤g) ↔ i ∧ 200*b≤g := by
  unfold allowed at *
  grind

theorem supplement (i : Prop) (g b x : Nat) (h : 0<b) : allowed «rabbi-yose-b-chalafta» i (g+x) b ↔ 200*b-g≤x := by
  unfold allowed at *
  grind

end Talmud.SaplingIntent
