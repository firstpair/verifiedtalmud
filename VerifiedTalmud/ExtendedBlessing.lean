import VerifiedTalmud.Catalog
/-! 16b:3–4. RECONCILIATION The lengthened blessing belongs to both counts. -/
namespace Talmud.ExtendedBlessing
open Catalog

def accounts (p : Person) (base fresh extended total : Nat) :=
  p = «rav-nahman-b-yitzhak» ∧ base = 18 ∧ base + fresh = total ∧ total = 24 ∧ fresh + extended = 7

theorem counts (a b : Nat) : accounts «rav-nahman-b-yitzhak» 18 a b 24 ↔ a = 6 ∧ b = 1 := by
  simp [accounts]; omega

theorem overlap (a b c d : Nat) (h : accounts «rav-nahman-b-yitzhak» a b c d) :
    a + 7 = d + 1 ∧ a - c + 7 = d := by
  unfold accounts at h; omega

end Talmud.ExtendedBlessing
