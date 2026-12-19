import VerifiedTalmud.Catalog
/-! 113b:1–2. Kid of goats. Unspecified includes cow and ewe. -/
namespace Talmud.KidOfGoats
open Catalog

def paragraph1 : List String := ["כאן", "גדי", "עזים", "הא", "כל", "מקום", "שנאמר", "גדי", "סתם", "אפילו", "פרה", "ורחל", "במשמע"]
def paragraph2 : List String := ["ולילף", "מיניה", "כתיב", "קרא", "אחרינא", "(בראשית", "כז,", "טז)", "ואת", "עורות", "גדיי", "העזים", "כאן", "גדיי", "העזים", "הא", "כל", "מקום", "שנאמר", "גדי", "סתם", "אפילו", "פרה", "ורחל", "במשמע"]

def words : List String := paragraph1 ++ paragraph2
abbrev includes3986 (specified : Bool) : Bool := !specified

theorem textualCase  :
    ((words.drop 0).take 3 = ["כאן", "גדי", "עזים"]) ∧
    (includes3986 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 10 = ["הא", "כל", "מקום", "שנאמר", "גדי", "סתם", "אפילו", "פרה", "ורחל", "במשמע"]) ∧
    (includes3986 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KidOfGoats
