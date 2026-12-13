import VerifiedTalmud.Catalog
/-! 4:6:1–3. Rabbi Yudan reconciles the two uses of minor. Count the specified signs, holding other qualifications fixed. -/
namespace Talmud.YudanDistinction
open Catalog

def side (p : Person) (n : Nat) := p = «rabbi-yudan» ∧ 2 ≤ n
theorem oneMore (n : Nat) : (¬ side «rabbi-yudan» n ∧ side «rabbi-yudan» (n+1)) ↔ n = 1 := by
  simp [side]; omega
theorem opposite (a b : Nat) :
    (side «rabbi-yudan» a ∧ ¬ side «rabbi-yudan» b) ↔ 2 ≤ a ∧ b ≤ 1 := by
  simp [side]; omega

end Talmud.YudanDistinction
