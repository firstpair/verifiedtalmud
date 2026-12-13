import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 37b:11. Rabbi Yirmeya cites Rabbi Eliezer’s field replacement rule against the Sages’ return of the flooded field.
MODEL: Assume fungible productive value p before and r after flooding. Compare supplemental replacement value with simply handing back the remaining property. This valuation proxy does not identify either amora’s position.
-/
namespace Talmud.FloodedFieldRestitution
open Catalog

def test (v : Person) (u : Prop) (p r x : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (r≤p ∧ ((u ∧ r+x=p) ∨ (¬u ∧ x=0)))

theorem criterion (p r x : Nat) :
    test «rabbi-eliezer-b-hyrcanus» True p r x ∧ test «rabbi-eliezer-b-hyrcanus» False p r x ↔ p=r ∧ x=0 := by
  simp [test] at * <;> grind

theorem boundary (p r x y : Nat) (h : test «rabbi-eliezer-b-hyrcanus» True p r x) (k : test «rabbi-eliezer-b-hyrcanus» False p r y) :
    x-y=p-r ∧ (r=0 → x=p) := by
  simp [test] at * <;> omega

end Talmud.FloodedFieldRestitution
