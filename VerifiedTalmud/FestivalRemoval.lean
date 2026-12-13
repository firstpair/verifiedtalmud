import VerifiedTalmud.Catalog

namespace Talmud.FestivalRemoval
open Catalog

/- SOURCE: Avodah Zarah 6b:13–15.
MODELING: Use Judah’s Festival example as explained by Nahman bar Yitzhak. Measure time for removal and remaining time to the last permitted instant in equal units. -/

def fits (r p : Person) (start duration deadline : Nat) := r=«rav-nahman-b-yitzhak» ∧ p=«rabbi-yehudah-b-ilai» ∧ start+duration≤deadline

theorem latest (s d t : Nat) (h : d≤t) : fits «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» s d t ↔ s≤t-d := by
  unfold fits at *
  grind

theorem edge (s d t : Nat) : fits «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» s d t ∧ ¬fits «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» (s+1) d t ↔ s+d=t := by
  unfold fits at *
  grind

end Talmud.FestivalRemoval
