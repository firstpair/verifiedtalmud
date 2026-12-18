import VerifiedTalmud.Catalog
/-! 20b:9. Fear, rape and hatred. Confusion and brazenness. -/
namespace Talmud.ChildrenOfNineTraits
open Catalog

def words : List String := ["בני", "אימה", "בני", "אנוסה", "בני", "שנואה", "בני", "נידוי", "בני", "תמורה", "בני", "מריבה", "בני", "שכרות", "בני", "גרושת", "הלב", "בני", "ערבוביא", "בני", "חצופה"]

abbrev traits2879 : List String := ["fear","rape","hatred","ostracism","substitution","quarrel","drunkenness","divorce of heart","confusion","brazen"]

theorem textualCase  :
    ((words.drop 0).take 6 = ["בני", "אימה", "בני", "אנוסה", "בני", "שנואה"]) ∧
    (traits2879.take 3 = ["fear","rape","hatred"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["בני", "ערבוביא", "בני", "חצופה"]) ∧
    (traits2879.getLast? = some "brazen") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChildrenOfNineTraits
