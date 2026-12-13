import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 6:4:4. Meir and Judah agree on ten huts but differ on the route. Yose proposes five. His son’s number is two in the Hebrew against five in the English.
MODEL: Compare distances in half-stadia using §1. Separate a hypothetical uniform capacity from actual hut placement.
-/
namespace Talmud.HutDistances
open Catalog

def route (v : Person) := if v=«rabbi-meir» then 12 else 10

def consistent (v : Person) (stadia : Nat) := 15*route v=2*stadia

theorem identify (s : Nat) :
    (consistent «rabbi-meir» s ∧ ¬consistent «rabbi-yehudah-b-ilai» s) ↔ s=90 := by
  simp [consistent, route, «rabbi-meir», «rabbi-yehudah-b-ilai»]; omega

theorem longer (n : Nat) :
    (15*route «rabbi-yehudah-b-ilai» ≤ 10*n ∧ 10*n < 15*route «rabbi-meir») ↔
      15≤n ∧ n<18 := by
  simp [route,«rabbi-meir»,«rabbi-yehudah-b-ilai»]; omega

def huts (v : Person) := if v=«rabbi-yose-b-chalafta» then 5 else 10

theorem consolidation (k n : Nat) :
    huts «rabbi-yose-b-chalafta» * k ≥ huts «rabbi-yehudah-b-ilai» * n ↔ k≥2*n := by
  simp [huts,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»]; omega

end Talmud.HutDistances
