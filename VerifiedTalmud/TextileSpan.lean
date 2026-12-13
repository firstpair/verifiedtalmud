import VerifiedTalmud.Catalog

namespace Talmud.TextileSpan
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 13:4:1–2.
MODELING: Compare the double-span dyeing threshold with the one-span measure for weaving two threads. Do not use the separate carrying standard. -/

def textileSpan (spanSize : Nat) (length : Nat) := spanSize≤length ∧ length<2*spanSize

theorem criterion (spanSize : Nat) (length : Nat) : textileSpan spanSize length ↔ spanSize≤length ∧ length-spanSize<spanSize := by
  unfold textileSpan at *
  grind

theorem consequence (spanSize : Nat) (length : Nat) : textileSpan spanSize length ∧ ¬textileSpan spanSize (length+1) ↔ 0<spanSize ∧ length+1=2*spanSize := by
  unfold textileSpan at *
  grind

end Talmud.TextileSpan
