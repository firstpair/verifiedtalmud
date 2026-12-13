import VerifiedTalmud.Catalog
/-! 21b:2. Lower ranks encode closer relations among already eligible relatives. -/
namespace Talmud.NearerRedeemer
open Catalog

def first (p : Person) (a b : Nat) := p = «rav-nahman-b-yitzhak» ∧ a < b
theorem chain (a b c : Nat) (u : first «rav-nahman-b-yitzhak» a b) (v : first «rav-nahman-b-yitzhak» b c) :
    first «rav-nahman-b-yitzhak» a c ∧ ¬ first «rav-nahman-b-yitzhak» c a := by simp [first] at *; omega
theorem ties (a b : Nat) : (¬ first «rav-nahman-b-yitzhak» a b ∧ ¬ first «rav-nahman-b-yitzhak» b a) ↔ a = b := by
  simp [first]; omega

end Talmud.NearerRedeemer
