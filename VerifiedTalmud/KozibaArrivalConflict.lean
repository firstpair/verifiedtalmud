import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:5:13. Akiva identifies Bar Koziba as messiah. Yoḥanan ben Torta replies with a prediction beyond Akiva’s life.
MODEL: Test only the timing implications, reading the bracketed negative as printed. Treat identification now as arrival by the encounter and the reply as later than a future marker.
-/
namespace Talmud.KozibaArrivalConflict
open Catalog

def test (v : Person) (candidate : Person) (encounter later arrival : Nat) := candidate=«bar-kokhba» ∧ (v=«rabbi-akiva» ∧ arrival≤encounter ∨ v=«rabbi-yohanan-b-torta» ∧ later<arrival)

theorem criterion (e l a : Nat) (_h : e≤l) :
    ¬(test «rabbi-akiva» «bar-kokhba» e l a ∧ test «rabbi-yohanan-b-torta» «bar-kokhba» e l a) := by
  simp [test,«rabbi-akiva»,«rabbi-yohanan-b-torta»,«bar-kokhba»] at * <;> grind

theorem boundary (e l a : Nat) :
    ¬test «rabbi-akiva» «bar-kokhba» e l a ∧ ¬test «rabbi-yohanan-b-torta» «bar-kokhba» e l a ↔ e<a ∧ a≤l := by
  simp [test,«rabbi-akiva»,«rabbi-yohanan-b-torta»,«bar-kokhba»] at * <;> grind

end Talmud.KozibaArrivalConflict
