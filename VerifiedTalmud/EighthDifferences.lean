import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 47a:5. Even Judah’s eight days of water libation leave two cited differences on day eight.
MODEL: Test a proposed minimum count of distinctions against the two inventories, not an actual halakhic threshold.
-/
namespace Talmud.EighthDifferences
open Catalog

def support (v : Option Person) (threshold : Nat) :=
  threshold ≤ if v=some «rabbi-yehudah-b-ilai» then 2 else 3

theorem fragile (t : Nat) :
    support none t ∧ ¬support (some «rabbi-yehudah-b-ilai») t ↔ t=3 := by
  simp [support]; omega

theorem robust (t : Nat) :
    support none t ∧ support (some «rabbi-yehudah-b-ilai») t ∧ 1<t ↔ t=2 := by
  simp [support]; omega

end Talmud.EighthDifferences
