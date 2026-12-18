import VerifiedTalmud.Catalog
/-! 88b:1. The flag says whether the substance counts as dust. “With dust.” -/
namespace Talmud.CoverItWithDust
open Catalog

def words : List String := ["ונסורת", "של", "חרשין", "דקה", "וסיד", "וחרסית", "לבנה", "ומגופה", "שכתשן", "ת\"ל", "וכסהו", "יכול", "שאני", "מרבה", "אף", "זבל", "הגס", "וחול", "הגס", "ושחיקת", "כלי", "מתכות", "ולבנה", "ומגופה", "שלא", "כתשן", "וקמח", "וסובין", "ומורסן", "ת\"ל", "בעפר"]

abbrev covers3080 (dust : Bool) : Bool := dust

theorem textualCase  :
    ((words.drop 9).take 2 = ["ת\"ל", "וכסהו"]) ∧
    (covers3080 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 2 = ["ת\"ל", "בעפר"]) ∧
    (covers3080 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoverItWithDust
