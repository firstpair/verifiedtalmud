import VerifiedTalmud.Catalog
/-! 165b:17–18. At least two. The flag says whether the lower; follow it. -/
namespace Talmud.LowerFollowsInDeed
open Catalog

def paragraph17 : List String := ["כסף", "זוזין", "דאינון", "ונמחק", "אין", "פחות", "משתים", "כסף", "סלעין", "דאינון", "ונמחק", "אין", "פחות", "משתים", "דרכונות", "דאינון", "ונמחק", "אין", "פחות", "משתים"]
def paragraph18 : List String := ["כתוב", "בו", "מלמעלה", "מנה", "ומלמטה", "מאתים", "מלמעלה", "מאתים", "ומלמטה", "מנה", "הכל", "הולך", "אחר", "התחתון", "א\"כ", "למה", "כותבין", "את", "העליון", "שאם", "תמחק", "אות", "אחת", "מן", "התחתון", "ילמד", "מן", "העליון:"]

def words : List String := paragraph17 ++ paragraph18
abbrev follows4380 (lower : Bool) : Bool := lower

theorem textualCase  :
    ((words.drop 0).take 7 = ["כסף", "זוזין", "דאינון", "ונמחק", "אין", "פחות", "משתים"]) ∧
    (follows4380 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 4 = ["הכל", "הולך", "אחר", "התחתון"]) ∧
    (follows4380 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LowerFollowsInDeed
