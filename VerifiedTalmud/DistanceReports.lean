import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 6:6:2. Compare Eliezer, Yehuda and Akiva on two sets of liability figures.
MODEL: Numeric comparison of the two rows for discontinuous spread alone. Exclude continuous spread and water crossings.
-/
namespace Talmud.DistanceReports
open Catalog

def figure (v : Person) (wind : Bool) :=
  if v = «rabbi-eliezer-b-hyrcanus» then (if wind then 30 else 16)
  else if v = «rabbi-yehudah-b-ilai» then (if wind then 50 else 30)
  else (if wind then 100 else 50)

theorem matched (b : Bool) :
    figure «rabbi-eliezer-b-hyrcanus» b < figure «rabbi-yehudah-b-ilai» b ∧
      figure «rabbi-yehudah-b-ilai» b < figure «rabbi-akiva» b := by
  cases b <;> decide

theorem overlap (x : Nat) :
    ((x = figure «rabbi-eliezer-b-hyrcanus» true ∨ x = figure «rabbi-yehudah-b-ilai» true ∨ x = figure «rabbi-akiva» true) ∧
     (x = figure «rabbi-eliezer-b-hyrcanus» false ∨ x = figure «rabbi-yehudah-b-ilai» false ∨ x = figure «rabbi-akiva» false))
      ↔ x = 30 ∨ x = 50 := by
  simp [figure, «rabbi-akiva», «rabbi-eliezer-b-hyrcanus», «rabbi-yehudah-b-ilai»]
  omega

end Talmud.DistanceReports
