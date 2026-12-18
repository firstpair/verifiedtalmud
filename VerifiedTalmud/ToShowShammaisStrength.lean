import VerifiedTalmud.Catalog
/-! 2b:4–5. The flag says whether one follows Beit Shammai. To show Beit Shammai permit even the newborn. -/
namespace Talmud.ToShowShammaisStrength
open Catalog

def paragraph4 : List String := ["במאי", "אוקימתא", "בתרנגולת", "העומדת", "לגדל", "ביצים", "ומשום", "מוקצה", "אי", "הכי", "אדמפלגי", "בביצה", "לפלגו", "בתרנגולת"]
def paragraph5 : List String := ["להודיעך", "כחן", "דבית", "שמאי", "דבנולד", "שרי"]

def words : List String := paragraph4 ++ paragraph5
abbrev permitsEgg3221 (shammai : Bool) : Bool := shammai

theorem textualCase  :
    ((words.drop 8).take 6 = ["אי", "הכי", "אדמפלגי", "בביצה", "לפלגו", "בתרנגולת"]) ∧
    (permitsEgg3221 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["להודיעך", "כחן", "דבית", "שמאי", "דבנולד", "שרי"]) ∧
    (permitsEgg3221 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToShowShammaisStrength
