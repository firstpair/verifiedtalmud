import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 15a:1-3. Abaye and Rava dispute the unplanned post only given prior reliance.
MODEL: Consider an otherwise satisfactory accidental post. Previous reliance and original intent are distinct. The partition analogy is only a suggestion.
-/
namespace Talmud.UnplannedSidePost
open Catalog

def test (v : Person) (r i : Prop) := r ∧ (v=«abaye» ∨ v=«rava» ∧ i)

def attribution1 : List String := ["איתמר", "לחי", "העומד", "מאליו", "אביי", "אמר", "הוי", "לחי", "רבא", "אמר", "לא", "הוי", "לחי"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution1.drop 4).take 3 = ["אביי", "אמר", "הוי"]) else
  false

theorem criterion (r i : Prop) :
    test «abaye» r i ∧ ¬test «rava» r i ↔ r ∧ ¬i := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (r i : Prop) :
    (participant «abaye» = true) ∧
    ((test «rava» r i ↔ test «rava» (¬r) i) ↔ ¬i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.UnplannedSidePost
