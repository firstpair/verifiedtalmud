import VerifiedTalmud.Catalog

namespace Talmud.ReadingLength
open Catalog

/- SOURCE: Taanit 26a:8.
MODELING: Count reading assignments rather than distinct individuals. Use two readers per long portion and one per short portion. -/

def assignment (longCount : Nat) (shortCount : Nat) (readers : Nat) := readers=2*longCount+shortCount

theorem recovery (longCount : Nat) (shortCount : Nat) (readers : Nat) : assignment longCount shortCount readers → readers-(longCount+shortCount)=longCount := by
  unfold assignment at *
  grind

theorem feasibleBounds (n : Nat) (k : Nat) : n≤k → k≤2*n → ∃ l s : Nat, l+s=n ∧ assignment l s k := by
  intro h j; exact ⟨k-n,2*n-k,by unfold assignment; omega⟩

end Talmud.ReadingLength
