import VerifiedTalmud.Catalog

namespace Talmud.WidowSequence
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 3:8:1–3.
MODELING: Use Haggai’s report of Zeira. Compare distinct dates of divorce and marriage with the last death. -/

def covered (r p : Person) (d m endTime : Nat) := r=«rabbi-haggai» ∧ p=«rav-zera» ∧ ((d<m ∧ m<endTime) ∨ (m<d ∧ d<endTime))

theorem last (d m t : Nat) (h : d≠m) : covered «rabbi-haggai» «rav-zera» d m t ↔ max d m<t := by
  unfold covered at *
  grind

theorem swap (d m t : Nat) : covered «rabbi-haggai» «rav-zera» d m t ↔ covered «rabbi-haggai» «rav-zera» m d t := by
  unfold covered at *
  grind

end Talmud.WidowSequence
