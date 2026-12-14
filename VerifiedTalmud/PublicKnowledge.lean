import VerifiedTalmud.Catalog

namespace Talmud.PublicKnowledge
open Catalog

/- SOURCE: Yevamot 78b:11.
MODELING: Use the distinction Zeira reports from Rav Yehuda as a narrative model only. Known is fully public, mixed denotes partial publicity, and three is an inclusive upper bound for the latter. -/

def compatible (reporter source : Person) (g : Nat) (k m : Prop) := reporter=«rav-zera» ∧ source=«rav-yehudah-b-yechezkel» ∧ (k ∨ (m ∧ g≤3))

theorem beyondTheBoundary (generation : Nat) (known : Prop) (mixed : Prop) : 3<generation → (compatible «rav-zera» «rav-yehudah-b-yechezkel» generation known mixed ↔ known) := by
  unfold compatible at *
  grind

theorem lastGeneration (generation : Nat) (known : Prop) (mixed : Prop) : compatible «rav-zera» «rav-yehudah-b-yechezkel» generation known mixed ∧ ¬compatible «rav-zera» «rav-yehudah-b-yechezkel» (generation+1) known mixed ↔ mixed ∧ ¬known ∧ generation=3 := by
  unfold compatible at *
  grind

end Talmud.PublicKnowledge
