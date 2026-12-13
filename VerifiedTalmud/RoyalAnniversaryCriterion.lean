import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 8a:5. Rabbi Meir’s list includes royal death anniversaries and the Sages condition them on burning.
MODEL: For a collection of such anniversaries partition b with burning and n without. Compare counts x under Rabbi Meir and y under the Sages, excluding private celebrations.
-/
namespace Talmud.RoyalAnniversaryCriterion
open Catalog

def test (v : Person) (b n x y : Nat) := v=«rabbi-meir» ∧ (x=b+n ∧ y=b)

theorem criterion (b n x y : Nat) (q : test «rabbi-meir» b n x y) :
    y≤x ∧ x-y=n := by
  simp [test] at * <;> grind

theorem boundary (b n x y k : Nat) (q : test «rabbi-meir» b n x y) (h : k≤n) :
    test «rabbi-meir» (b+k) (n-k) x (y+k) ∧ (x=y+k ↔ n=k) := by
  simp [test] at * <;> grind

end Talmud.RoyalAnniversaryCriterion
