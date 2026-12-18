import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 79a:9-15. A visible reduction inside the house answers the objection to Rav Huna’s restriction on taking hay.
MODEL: Measure depletion in handbreadths and distinguish advance permission to remove hay from retaining a ten-handbreadth partition afterward. Count successful removal with continued separate use only.
-/
namespace Talmud.HayHeightVisibility
open Catalog

def test (v : Person) (d : Prop) (h x : Nat) := v=«rav-huna» ∧ (d ∧ x+10≤h)

def attribution10 : List String := ["ולאוקמי", "שרי", "והאמר", "רב", "הונא", "אמר", "רבי", "חנינא", "מעמיד", "אדם", "את", "בהמתו", "על", "גבי", "עשבים", "בשבת", "ואין", "מעמיד", "אדם", "את", "בהמתו", "על", "גבי", "מוקצה", "בשבת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution10.drop 6).take 2 = ["רבי", "חנינא"]) else
  false

theorem criterion (d : Prop) (h x : Nat) (h1 : test «rav-huna» d h x) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    (test «rav-huna» d h (x+1) ↔ h-x>10) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (d : Prop) (h x y : Nat) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    (test «rav-huna» d h (x+y) ↔ test «rav-huna» d h x ∧ test «rav-huna» d (h-x) y) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.HayHeightVisibility
