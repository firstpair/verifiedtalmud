import VerifiedTalmud.Catalog

namespace Talmud.GoldConversion
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 6:3:3.
MODELING: Contrast Yohanan's face-value treatment of gold with jewelry destined for coinage. Use exact cross multiplication in indivisible accounting units. -/

def face (p : Person) (value : Nat) (credit : Nat) := p=«rabbi-yochanan-b-napacha» ∧ credit=value

def enhanced (value : Nat) (credit : Nat) := 2*credit=3*value

theorem agreementAtZero (value : Nat) (credit : Nat) : face «rabbi-yochanan-b-napacha» value credit ∧ enhanced value credit ↔ value=0 ∧ credit=0 := by
  unfold face enhanced at *
  grind

theorem exactPremium (value : Nat) (credit : Nat) : enhanced value credit → 2*(credit-value)=value := by
  unfold enhanced at *
  grind

end Talmud.GoldConversion
