import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:5:3. Two reports of Eliezer reverse the usual direction and the exception. The English of §1 stops before that Hebrew detail.
MODEL: At each corner, track separately whether it is the exceptional corner in either report. Do not harmonize “in front” with the diagonal gloss.
-/
namespace Talmud.CornerDirections
open Catalog

def upward (v : Person) (later : Bool) (exceptional : Prop) :=
  v=«rabbi-eliezer-b-hyrcanus» ∧ if later then exceptional else ¬exceptional

theorem agrees (a b : Prop) :
    (upward «rabbi-eliezer-b-hyrcanus» false a ↔
      upward «rabbi-eliezer-b-hyrcanus» true b) ↔ ¬(a↔b) := by
  simp [upward]; grind

theorem cannotAlign (a b : Fin 4) :
    ¬∀ i : Fin 4, upward «rabbi-eliezer-b-hyrcanus» false (i=a) ↔
      upward «rabbi-eliezer-b-hyrcanus» true (i=b) := by
  intro h
  have x := h 0
  have y := h 1
  have z := h 2
  simp [upward] at x y z
  omega

end Talmud.CornerDirections
