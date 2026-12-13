import VerifiedTalmud.Catalog

namespace Talmud.LotterySeventeen
open Catalog

/- SOURCE: Yoma 26b:10–12.
MODELING: Use Hiyya’s reported range and the single additional assignment in the explanation of Judah’s baraita. Count only the lottery staff. -/

def schedule (p : Person) (base : Nat) := p=«rabbi-chiyya» ∧ 13≤base ∧ base≤16

def variant (p : Person) (base : Nat) (total : Nat) := p=«rabbi-yehudah-b-ilai» ∧ total=base+1

theorem upperWitness (base : Nat) (total : Nat) : schedule «rabbi-chiyya» base → variant «rabbi-yehudah-b-ilai» base total → (total=17 ↔ base=16) := by
  unfold schedule variant at *
  grind

theorem overlap (base : Nat) (total : Nat) : schedule «rabbi-chiyya» base → variant «rabbi-yehudah-b-ilai» base total → (schedule «rabbi-chiyya» total ↔ base≤15) := by
  unfold schedule variant at *
  grind

end Talmud.LotterySeventeen
