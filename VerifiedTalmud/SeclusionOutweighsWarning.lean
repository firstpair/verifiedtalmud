import VerifiedTalmud.Catalog
/-! 2b:14–17. The flags say whether the act forbids her like defilement, whether it is the main cause, and whether it begins the defilement. Seclusion has the first, warning the second. Seclusion is the beginning of defilement. -/
namespace Talmud.SeclusionOutweighsWarning
open Catalog

def paragraph14 : List String := ["ומה", "ראית", "מסתברא", "סתירה", "עדיפא", "שכן", "אוסרתה", "כטומאה"]
def paragraph15 : List String := ["אדרבה", "קינוי", "עדיף", "שכן", "עיקר", "גרם", "לה"]
def paragraph16 : List String := ["אי", "לאו", "סתירה", "קינוי", "מי", "איכא", "ואי", "לאו", "קינוי", "סתירה", "מאי", "אהני"]
def paragraph17 : List String := ["אפ\"ה", "סתירה", "עדיפא", "דאתחלתא", "דטומאה", "היא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev weight2216 (forbids main beginning : Bool) : Nat := (if beginning then 2 else 0) + (if forbids then 1 else 0) + (if main then 1 else 0)

theorem textualCase  :
    ((words.drop 2).take 6 = ["מסתברא", "סתירה", "עדיפא", "שכן", "אוסרתה", "כטומאה"] ∧
     (words.drop 8).take 7 = ["אדרבה", "קינוי", "עדיף", "שכן", "עיקר", "גרם", "לה"]) ∧
    (weight2216 true false false = weight2216 false true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 6 = ["אפ\"ה", "סתירה", "עדיפא", "דאתחלתא", "דטומאה", "היא"]) ∧
    (weight2216 false true false < weight2216 true false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeclusionOutweighsWarning
