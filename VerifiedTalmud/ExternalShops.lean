import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 68a:2-3. Rav Yosef cites the inclusive bathhouse analogy. Rav Ashi also looks to the stated boundaries for the outside shops.
MODEL: Test the broad analogy against the boundary qualification with the press sale fixed.
-/
namespace Talmud.ExternalShops
open Catalog

def test (v : Person) (accessories bounds : Prop) := accessories ∧ (v=«rav-yosef-b-chiyya» ∨ bounds)

theorem distinguish (a b : Prop) :
    (test «rav-yosef-b-chiyya» a b ∧ ¬test «rav-ashi» a b) ↔ a ∧ ¬b := by
  simp [test,«rav-yosef-b-chiyya»,«rav-ashi»] at * <;> grind

theorem information (a b : Prop) (h : test «rav-yosef-b-chiyya» a b) :
    test «rav-ashi» a b ↔ b := by
  simp [test,«rav-yosef-b-chiyya»,«rav-ashi»] at * <;> grind

end Talmud.ExternalShops
