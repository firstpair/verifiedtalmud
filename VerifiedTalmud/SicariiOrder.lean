import VerifiedTalmud.Catalog
/-! 55b:9–10. The flag says whether he bought from the owner first. It stands. -/
namespace Talmud.SicariiOrder
open Catalog

def paragraph9 : List String := ["מתני׳", "לא", "היה", "סיקריקון", "ביהודה", "בהרוגי", "מלחמה", "מהרוגי", "המלחמה", "ואילך", "יש", "בה", "סיקריקון", "כיצד", "לקח", "מסיקריקון", "וחזר", "ולקח", "מבעל", "הבית", "מקחו", "בטל", "מבעל", "הבית", "וחזר", "ולקח", "מסיקריקון", "מקחו", "קיים"]
def paragraph10 : List String := ["לקח", "מן", "האיש", "וחזר", "ולקח", "מן", "האשה", "מקחו", "בטל", "מן", "האשה", "וחזר", "ולקח", "מן", "האיש", "מקחו", "קיים", "זו", "משנה", "ראשונה"]

def words : List String := paragraph9 ++ paragraph10
abbrev valid2315 (ownerFirst : Bool) := ownerFirst

theorem textualCase  :
    ((words.drop 14).take 8 = ["לקח", "מסיקריקון", "וחזר", "ולקח", "מבעל", "הבית", "מקחו", "בטל"]) ∧
    (valid2315 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 7 = ["מבעל", "הבית", "וחזר", "ולקח", "מסיקריקון", "מקחו", "קיים"]) ∧
    (valid2315 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SicariiOrder
