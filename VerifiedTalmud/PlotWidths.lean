import VerifiedTalmud.Catalog

namespace Talmud.PlotWidths
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 7:1:2.
MODELING: Compare only the two proposed widths. Use inclusive maxima, integer handbreadths, and an explicit conversion for a cubit. Hold all other field conditions fixed and avoid deciding the later questions about shape. -/

def withinWidth (p : Person) (c w : Nat) :=
  (p = «rabbi-haggai» ∧ w ≤ 4*c) ∨ (p = «rebbi-yose-b-rebbu-abun» ∧ w ≤ 10)

theorem gap (c w : Nat) :
    (withinWidth «rabbi-haggai» c w ∧ ¬ withinWidth «rebbi-yose-b-rebbu-abun» c w) ↔
      10 < w ∧ w ≤ 4*c := by
  have h : «rabbi-haggai» ≠ «rebbi-yose-b-rebbu-abun» := by decide
  simp [withinWidth,h,Ne.symm h]
  <;> omega

theorem conversion (c : Nat) :
    (∃ w, withinWidth «rabbi-haggai» c w ∧ ¬ withinWidth «rebbi-yose-b-rebbu-abun» c w) ↔
    3 ≤ c := by
  simp only [gap]
  constructor
  · rintro ⟨w,_,_⟩
    omega
  · intro h
    exact ⟨11,by omega⟩

theorem six (w : Nat) :
    (withinWidth «rabbi-haggai» 6 w ∧ ¬ withinWidth «rebbi-yose-b-rebbu-abun» 6 w) ↔
      11 ≤ w ∧ w ≤ 24 := by
  rw [gap]
  omega

end Talmud.PlotWidths
