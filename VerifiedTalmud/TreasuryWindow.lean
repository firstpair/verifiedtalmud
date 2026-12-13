import VerifiedTalmud.Catalog

namespace Talmud.TreasuryWindow
open Catalog

/- SOURCE: Meilah 20a:4–7.
MODELING: Separate transfer of custody, alteration and visible benefit. Restrict to an unchanged item still under the treasurer’s control. The last test represents Aḥa’s proposed alternative to inferring detachment. -/

def useTest (who : Person) (detached visible : Prop) (value unit : Nat) :=
  who = «rav-aha-b-rav-iqa» ∧ unit ≤ value ∧ (detached ∨ visible)
def placement (p : Person) (value unit : Nat) :=
  p = «rav» ∧ unit ≤ value

theorem explains (d : Prop) (v u : Nat) :
    useTest «rav-aha-b-rav-iqa» d True v u ↔ placement «rav» v u := by
  simp [useTest,placement]

theorem identifiable (visible : Prop) (v u : Nat) :
    useTest «rav-aha-b-rav-iqa» True visible v u ∧
    ¬ useTest «rav-aha-b-rav-iqa» False visible v u ↔ u ≤ v ∧ ¬ visible := by
  by_cases h : u ≤ v <;> simp [useTest,h]

theorem unchanged (u : Nat) (h : 0 < u) :
    ¬ placement «rav» (u-1) u ∧
    useTest «rav-aha-b-rav-iqa» False True u u := by
  simp [placement,useTest]
  omega

end Talmud.TreasuryWindow
