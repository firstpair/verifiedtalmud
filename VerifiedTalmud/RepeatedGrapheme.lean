import VerifiedTalmud.Catalog

namespace Talmud.RepeatedGrapheme
open Catalog

/- SOURCE: Shabbat 103b:1.
MODELING: Restrict Judah’s examples to complete two-mark units of one kind. Compare a hypothetical test requiring two distinct kinds without assigning it to the anonymous position. -/

def exampleCase (p : Person) (marks : Nat) (kinds : Nat) := p=«rabbi-yehudah-b-ilai» ∧ marks=2 ∧ kinds=1

theorem shortfall (marks : Nat) (kinds : Nat) : exampleCase «rabbi-yehudah-b-ilai» marks kinds → marks≥2 ∧ ¬kinds≥2 := by
  unfold exampleCase at *
  grind

theorem reconstruction (marks : Nat) (kinds : Nat) : marks=2 → 0<kinds → (exampleCase «rabbi-yehudah-b-ilai» marks kinds ↔ kinds<2) := by
  unfold exampleCase at *
  grind

end Talmud.RepeatedGrapheme
