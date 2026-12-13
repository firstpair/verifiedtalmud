import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 54b:10. Rabbi Yohanan’s teaching about remembering the righteous supports the blessing over Lot alongside judgment for his wife.
MODEL: Count the two subjects separately with one formula per subject. Flags l and x select the two subjects, n counts formulas and p records inclusion of praise.
-/
namespace Talmud.LotPairedBlessings
open Catalog

def test (v w : Person) (l x p : Prop) (n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«lot» ∧ ((l ↔ p) ∧ ((l ∧ x ∧ n=2) ∨ (¬(l ↔ x) ∧ n=1) ∨ (¬l ∧ ¬x ∧ n=0)))

theorem criterion (l p : Prop) (n : Nat) (q : test «rabbi-yochanan-b-napacha» «lot» l True p n) :
    (n=2 ↔ p) ∧ (n=1 ↔ ¬l) := by
  simp [test,«rabbi-yochanan-b-napacha»,«lot»] at * <;> grind

theorem boundary (l p : Prop) (n : Nat) (q : test «rabbi-yochanan-b-napacha» «lot» l True p n) :
    test «rabbi-yochanan-b-napacha» «lot» l False p (n-1) ∧ 0<n := by
  simp [test,«rabbi-yochanan-b-napacha»,«lot»] at * <;> grind

end Talmud.LotPairedBlessings
