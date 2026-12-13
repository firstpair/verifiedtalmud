import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 5b:11-12. The parable addressed to Naḥman moves from benefits the tree already has to the wish concerning its plantings. The local text breaks off during that wish.
MODEL: Use Naḥman as addressee per the English context. Test a proposed extension of the existing three benefits to each planting, without supplying missing text.
-/
namespace Talmud.SaplingBlessingReach
open Catalog

def test (v : Person) (planted sweet shade water : Nat → Prop) := v=«rav-nachman-b-yaakov» ∧ ∀ i, planted i → sweet i ∧ shade i ∧ water i

theorem criterion (a b s h w : Nat → Prop) :
    test «rav-nachman-b-yaakov» (fun i => a i ∨ b i) s h w ↔ test «rav-nachman-b-yaakov» a s h w ∧ test «rav-nachman-b-yaakov» b s h w := by
  simp [test] at * <;> grind

theorem boundary (a s h w : Nat → Prop) (_k : test «rav-nachman-b-yaakov» a s h w) (i : Nat) :
    test «rav-nachman-b-yaakov» (fun j => a j ∨ j=i) s h w ↔ s i ∧ h i ∧ w i := by
  simp [test] at * <;> grind

end Talmud.SaplingBlessingReach
