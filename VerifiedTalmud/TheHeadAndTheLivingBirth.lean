import VerifiedTalmud.Catalog
/-! 29a:15. Compare the reversed fragmented case with ordinary emergence under the anonymous reading. Use majority for limbs and head for the ordinary threshold. Model the life requirement only for the ordinary head route. Leave the reversed case fixed for comparison. -/
namespace Talmud.TheHeadAndTheLivingBirth
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "יצא", "מחותך", "(או)", "מסורס", "משיצא", "רובו", "הרי", "זה", "כילוד", "הא", "כתקנו", "הראש", "פוטר", "ר'", "יוסי", "אומר", "משיצא", "כתקנו", "לחיים"]

abbrev counts1970 (proper head majority alive strict : Bool) := if proper then head && (!strict || alive) else majority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (h m a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 9 = ["יצא", "מחותך", "(או)", "מסורס", "משיצא", "רובו", "הרי", "זה", "כילוד"]) ∧
    (counts1970 false h m a false ≠ counts1970 true h m a false ↔ m ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> cases a <;> decide

theorem consequence (p h m a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 10 = ["הא", "כתקנו", "הראש", "פוטר", "ר'", "יוסי", "אומר", "משיצא", "כתקנו", "לחיים"]) ∧
    (counts1970 p h m a false ≠ counts1970 p h m a true ↔ p = true ∧ h = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> cases m <;> cases a <;> decide

end Talmud.TheHeadAndTheLivingBirth
