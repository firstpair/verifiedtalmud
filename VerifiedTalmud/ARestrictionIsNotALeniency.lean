import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8a:8–9. Compare the two animal choices in the objection. True denotes the ewe and false the female goat. Rav Kahana explains that the restriction removes an option. A leniency in this comparison would add one. His numbered identity is left open. -/
namespace Talmud.ARestrictionIsNotALeniency
open Catalog

def paragraph8 : List String := ["דמייתי", "שעירה", "ולא", "כשבה"]
def paragraph9 : List String := ["אמר", "רב", "כהנא", "אנן", "חלק", "להקל", "קאמרינן", "והאי", "חלק", "להחמיר", "הוא"]

def words : List String := paragraph8 ++ paragraph9
abbrev allowed (restricted ewe : Bool) := !(restricted && ewe)

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 5).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (e : Bool) :
    ((words.drop 0).take 4 = ["דמייתי", "שעירה", "ולא", "כשבה"]) ∧
    (allowed false e ≠ allowed true e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 4).take 11 = ["אמר", "רב", "כהנא", "אנן", "חלק", "להקל", "קאמרינן", "והאי", "חלק", "להחמיר", "הוא"]) ∧
    ((¬ ∃ e : Bool, allowed true e = true ∧ allowed false e = false) ∧ allowed false true ≠ allowed true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ARestrictionIsNotALeniency
