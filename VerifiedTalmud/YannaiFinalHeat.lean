import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 105b:2. An alternate transmission applies Rabbi Yannai’s heat distinction to final waters.
MODEL: Include the Gemara’s inference for first waters. Let h be the least level at which the hand recoils. A numerical scale and monotone response are assumptions.
-/
namespace Talmud.YannaiFinalHeat
open Catalog

def test (v : Person) (f : Prop) (h t : Nat) := v=«rabbi-yannai» ∧ (¬f ∨ t<h)

theorem criterion (h t : Nat) :
    test «rabbi-yannai» False h t ∧ ¬test «rabbi-yannai» True h t ↔ h≤t := by
  simp [test] at * <;> grind

theorem boundary (h t k : Nat) (q : ¬test «rabbi-yannai» True h t) :
    test «rabbi-yannai» True h (t-k) ↔ 0<h ∧ t-h<k := by
  simp [test] at * <;> omega

end Talmud.YannaiFinalHeat
