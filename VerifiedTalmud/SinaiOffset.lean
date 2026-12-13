import VerifiedTalmud.Catalog

namespace Talmud.SinaiOffset
open Catalog

/- SOURCE: Shabbat 86b:5.
MODELING: Use Sunday zero through Sabbath six. Rava’s shared Sabbath premise relates the first of Sivan to each proposed revelation date by modular counting, with no historical year assigned. -/

def fits (p : Person) (start day : Nat) :=
 p=rava ∧ start<7 ∧ (start+day-1)%7=6
def date (p : Person) (day : Nat) := p=«rabbi-yose-b-chalafta» ∧ day=7

theorem sunday (s d : Nat) (h : date «rabbi-yose-b-chalafta» d) : fits rava s d ↔ s=0 := by
  simp [date, fits] at *; omega

theorem monday (s : Nat) : fits rava s 6 ↔ s=1 := by
  simp [fits]; omega

end Talmud.SinaiOffset
