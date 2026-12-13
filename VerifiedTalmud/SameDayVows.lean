import VerifiedTalmud.Catalog

namespace Talmud.SameDayVows
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 10:3:1–2.
MODELING: Hila’s reading of repeated betrothals follows the Mishnah’s same-day sequence. Use the Jerusalem Ila key for the printed Hila name here only. Count completed betrothals and independent intervals. -/

def joint (p : Person) (betrothals : Nat) (gaps : Nat) := p=«rabbi-ila-jerusalem» ∧ (betrothals>0 ∧ gaps=0)

theorem criterion (betrothals : Nat) (gaps : Nat) (k : Nat) (h : 0<betrothals) : joint «rabbi-ila-jerusalem» (betrothals+k) gaps ↔ joint «rabbi-ila-jerusalem» betrothals gaps := by
  unfold joint at *
  grind

theorem consequence (betrothals : Nat) (gaps : Nat) : ¬joint «rabbi-ila-jerusalem» (betrothals+100) (gaps+1) := by
  unfold joint at *
  grind

end Talmud.SameDayVows
