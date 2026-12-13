import VerifiedTalmud.Catalog

namespace Talmud.AccompaniedLoan
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 8:1:1–3.
MODELING: Ila tests the owner’s engagement at the start of borrowing. Assume the engagement once made continues through the loan. Presence at death cannot cure a late engagement. -/

def exempt (p : Person) (owner : Nat) (cow : Nat) := p=«rabbi-ila-jerusalem» ∧ (owner≤cow)

theorem criterion (owner : Nat) (cow : Nat) : exempt «rabbi-ila-jerusalem» owner cow ∧ ¬exempt «rabbi-ila-jerusalem» (owner+1) cow ↔ cow=owner := by
  unfold exempt at *
  grind

theorem consequence (owner : Nat) (cow : Nat) (n : Nat) : exempt «rabbi-ila-jerusalem» (owner+n) (cow+n) ↔ exempt «rabbi-ila-jerusalem» owner cow := by
  unfold exempt at *
  grind

end Talmud.AccompaniedLoan
