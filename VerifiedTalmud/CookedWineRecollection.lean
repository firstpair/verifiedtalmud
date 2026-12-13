import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:3:5. Abbahu initially cites uncertainty about another preparation. Isaac prohibits the cooked wine, then Abbahu recalls Yoḥanan’s prohibition.
MODEL: Separate support for a verdict from proof of its attribution to Yoḥanan. Record only the two reports in this dialogue. Neither answers the earlier question about carenum.
-/
namespace Talmud.CookedWineRecollection
open Catalog

def test (v : Person) (authority : Person) (requireAttribution isaac recalled : Prop) := v=«rabbi-abahu» ∧ authority=«rabbi-yochanan-b-napacha» ∧ (isaac ∨ recalled) ∧ (requireAttribution → recalled)

theorem criterion (i r : Prop) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» False i r ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» True i r ↔ i ∧ ¬r := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (i : Prop) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» False i False ∧ test «rabbi-abahu» «rabbi-yochanan-b-napacha» True i True ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» True i False ↔ i := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.CookedWineRecollection
