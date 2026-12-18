import VerifiedTalmud.Catalog
/-! 3b:11–12. The flag says whether the rule needs exclusive counting; an egg is often sold by unit. An egg is not always counted. -/
namespace Talmud.EggAndExclusiveCounting
open Catalog

def paragraph11 : List String := ["וכי", "תימא", "ביצה", "חשובה", "ולא", "בטלה", "הניחא", "למאן", "דאמר", "כל", "שדרכו", "לימנות", "שנינו"]
def paragraph12 : List String := ["אלא", "למאן", "דאמר", "את", "שדרכו", "לימנות", "שנינו", "מאי", "איכא", "למימר"]

def words : List String := paragraph11 ++ paragraph12
abbrev significant2305 (exclusiveRule : Bool) := !exclusiveRule

theorem textualCase  :
    ((words.drop 6).take 7 = ["הניחא", "למאן", "דאמר", "כל", "שדרכו", "לימנות", "שנינו"]) ∧
    (significant2305 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 10 = ["אלא", "למאן", "דאמר", "את", "שדרכו", "לימנות", "שנינו", "מאי", "איכא", "למימר"]) ∧
    (significant2305 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EggAndExclusiveCounting
