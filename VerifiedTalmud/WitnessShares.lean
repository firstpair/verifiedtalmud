import VerifiedTalmud.Catalog
/-! 5a:2–4. Two equal shares. Abaye rejects partial lashes. Rava permits aggregation of monetary losses only. -/
namespace Talmud.WitnessShares
open Catalog

def meets (p : Person) (money : Bool) (share target : Nat) : Prop :=
  if p = «rava» ∧ money then share + share = target else share = target
theorem halves (s : Nat) (h : 0 < s) : meets «rava» true s (s+s) ∧
    ¬ meets «rava» false s (s+s) ∧ ¬ meets «abaye» false s (s+s) := by
  simp [meets]; omega
theorem totals (a b : Nat) (m : meets «rava» true a 200) (l : meets «abaye» false b 40) :
    a = 100 ∧ b+b = 80 := by simp [meets] at *; omega

end Talmud.WitnessShares
