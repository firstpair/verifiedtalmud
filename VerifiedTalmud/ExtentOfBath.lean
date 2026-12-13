import VerifiedTalmud.Catalog

namespace Talmud.ExtentOfBath
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 19:3:2–3.
MODELING: Abbahu reports Yohanan on the broad reading of the bath provision. Count references to care of the whole child versus care limited to the local site. This tests textual coverage only. -/

def distinguishes (p : Person) (localCount : Nat) (wider : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (localCount<localCount+wider)

theorem criterion (localCount : Nat) (wider : Nat) : distinguishes «rabbi-yochanan-b-napacha» localCount wider ↔ wider>0 := by
  unfold distinguishes at *
  grind

theorem consequence (localCount : Nat) (wider : Nat) (n : Nat) : distinguishes «rabbi-yochanan-b-napacha» (localCount+n) wider ↔ distinguishes «rabbi-yochanan-b-napacha» localCount wider := by
  unfold distinguishes at *
  grind

end Talmud.ExtentOfBath
