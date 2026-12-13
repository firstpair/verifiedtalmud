import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 102a:15-16. Rabbi Ḥanina speaks of collection after twenty-four generations. The preceding passage speaks of a twenty-fourth associated with each calamity.
MODEL: Compare the two numbers conditionally. Count one share per event and one elapsed generation per step. Do not assume one event per generation or equate the underlying debts.
-/
namespace Talmud.GenerationsAndShares
open Catalog

def test (v : Person) (generations events : Nat) (both : Prop) := v=«rabbi-chanina-b-chama» ∧ 24≤generations ∧ (both → 24≤events)

theorem criterion (g e : Nat) :
    test «rabbi-chanina-b-chama» g e False ∧ ¬test «rabbi-chanina-b-chama» g e True ↔ 24≤g ∧ e<24 := by
  simp [test] at * <;> grind

theorem boundary (g e k : Nat) :
    test «rabbi-chanina-b-chama» (g+k) (e+k) True ↔ max (24-g) (24-e)≤k := by
  simp [test] at * <;> grind

end Talmud.GenerationsAndShares
