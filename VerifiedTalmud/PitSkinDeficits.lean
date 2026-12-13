import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 35a:1-3. Rabbi Elazar ben Azarya reads a pair of pits and a single skin from the mixed plural and singular.
MODEL: Measure only the threshold for these items. Additional pieces are counted separately.
-/
namespace Talmud.PitSkinDeficits
open Catalog

def test (v : Person) (pits skins : Nat) := v=«rabbi-elazar-b-azaryah» ∧ 2≤pits ∧ 1≤skins

theorem shortfall (p s k : Nat) :
    (∃ a b, a+b=k ∧ test «rabbi-elazar-b-azaryah» (p+a) (s+b)) ↔ 2-p+(1-s)≤k := by
  constructor
  · rintro ⟨a,b,e,h⟩; unfold test at h; omega
  · intro h; exact ⟨2-p,k-(2-p),by omega,by simp [test]; omega⟩

theorem three (p s : Nat) (h : p+s=3) :
    test «rabbi-elazar-b-azaryah» p s ↔ p=2 ∧ s=1 := by
  simp [test] at * <;> omega

end Talmud.PitSkinDeficits
