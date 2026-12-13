import VerifiedTalmud.Catalog

namespace Talmud.StainDivision
open Catalog

/- SOURCE: Niddah 52b:16–17.
MODELING: Rava articulates Hanina ben Antigonus’s possible subtraction of a half-bean. Compare the rival attribution in half-bean units at the three-bean test. This is an attribution model only. -/

def enough (p : Person) (subtractHalf : Bool) (n : Nat) := p=«rabbi-hanina-b-antigonos» ∧ 6≤(if subtractHalf then n-1 else n)

theorem gap (n : Nat) : enough «rabbi-hanina-b-antigonos» false n ∧ ¬enough «rabbi-hanina-b-antigonos» true n ↔ n=6 := by
  simp [enough]; omega

theorem robust (n : Nat) : enough «rabbi-hanina-b-antigonos» false n ∧ enough «rabbi-hanina-b-antigonos» true n ↔ 7≤n := by
  simp [enough]; omega

end Talmud.StainDivision
