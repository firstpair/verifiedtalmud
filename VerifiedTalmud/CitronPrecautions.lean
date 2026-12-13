import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:2:6. Akiva’s citron as explained through Gamliel and Eliezer.
MODEL: Fix the year-two to year-three case and designation. Track redemption and giving to the poor as separate obligations.
-/
namespace Talmud.CitronPrecautions
open Catalog

def meets (v : Person) (r g : Prop) :=
  (v=«rabban-gamliel» → g) ∧ (v=«rabbi-eliezer-b-hyrcanus» → r)

theorem both (r g : Prop) :
    meets «rabban-gamliel» r g ∧ meets «rabbi-eliezer-b-hyrcanus» r g ↔ r ∧ g := by
  simp [meets,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»]; grind

theorem exclusive (r g : Prop) (h : ¬(r ∧ g)) :
    (meets «rabban-gamliel» r g ↔ meets «rabbi-eliezer-b-hyrcanus» r g) ↔ ¬r ∧ ¬g := by
  simp [meets,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»]; grind

end Talmud.CitronPrecautions
