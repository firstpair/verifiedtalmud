import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 72a:5-7. Rav Ashi requires equal work in four components. Six gold strands cannot be distributed equally.
MODEL: Use six base strands per component and a common whole number of gold strands. Compare arithmetic possibilities only.
-/
namespace Talmud.EqualGold
open Catalog

def test (v : Person) (gold total : Nat) := v=«rav-ashi» ∧ total=4*(6+gold)

theorem target (g : Nat) :
    test «rav-ashi» g 28 ↔ g=1 := by
  simp [test] at * <;> omega

theorem neighbors (t : Nat) (h : 28≤t) (k : t≤32) :
    (∃ g, test «rav-ashi» g t) ↔ t=28 ∨ t=32 := by
  constructor
  · rintro ⟨g,p⟩; unfold test at p; omega
  · intro q; exact ⟨t/4-6,by simp [test]; omega⟩

end Talmud.EqualGold
