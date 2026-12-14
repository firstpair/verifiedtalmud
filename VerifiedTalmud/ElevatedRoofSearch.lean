import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 1:1:10. The roof exemption needs three handbreadths of height and no prior use with leaven.
MODEL: Use integral heights. Capture only the stated exemption in the roof comparison, without identifying the ambiguous Rabbi Mana.
-/
namespace Talmud.ElevatedRoofSearch
open Catalog

def test (u : Prop) (h : Nat) := ¬u ∧ 3≤h

theorem criterion (u : Prop) (h x : Nat) :
    test u (h+x) ↔ ¬u ∧ 3-h≤x := by
  simp [test] at * <;> grind

theorem boundary (u : Prop) (h : Nat) :
    (∃ x, test u (h+x)) ↔ ¬u := by
  constructor
  · intro q
    obtain ⟨x,k⟩ := q
    exact k.1
  · intro q
    exact ⟨3,q,by omega⟩

end Talmud.ElevatedRoofSearch
