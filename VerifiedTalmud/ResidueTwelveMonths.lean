import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 34a:6-7. Shmuel supplies the twelve-month boundary while Rabbi Yohanan specifies the scope of each side.
MODEL: Apply the two reports jointly to the grape residues. At twelve completed months treat the waiting period as elapsed, with use and eating flags recording permission.
-/
namespace Talmud.ResidueTwelveMonths
open Catalog

def test (v w : Person) (u e : Prop) (n : Nat) := v=«shmuel-(amora)» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((n<12 ∧ ¬u ∧ ¬e) ∨ (12≤n ∧ u ∧ e))

theorem criterion (u e : Prop) (n : Nat) (h : test «shmuel-(amora)» «rabbi-yochanan-b-napacha» u e n) :
    (u ↔ e) ∧ (¬u ↔ n<12) := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (n k : Nat) (h : test «shmuel-(amora)» «rabbi-yochanan-b-napacha» False False n) :
    test «shmuel-(amora)» «rabbi-yochanan-b-napacha» True True (n+k) ↔ 0<12-n ∧ 12-n≤k := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ResidueTwelveMonths
