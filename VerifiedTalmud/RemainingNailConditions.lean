import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 60b:15-17. Rav Sheshet separates broken heads from uprooted nails and Rav Hisda distinguishes sandal sizes.
MODEL: Count broken heads as losses for the majority test and take the remaining four or five as maxima for the other case.
-/
namespace Talmud.RemainingNailConditions
open Catalog

def test (v : Person) (l : Prop) (n r : Nat) := r≤n ∧ (v=«rav-sheshet» ∧ 2*r<n ∨ v=«rav-chisda» ∧ (r≤4 ∨ l ∧ r≤5))

theorem criterion (n r : Nat) :
    test «rav-chisda» True n r ∧ ¬test «rav-chisda» False n r ↔ 5≤n ∧ r=5 := by
  simp [test,«rav-sheshet»,«rav-chisda»] at * <;> grind

theorem boundary (n r : Nat) :
    test «rav-sheshet» True n r ∧ ¬test «rav-chisda» True n r ↔ 5<r ∧ 2*r<n := by
  simp [test,«rav-sheshet»,«rav-chisda»] at * <;> grind

end Talmud.RemainingNailConditions
