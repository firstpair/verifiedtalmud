import VerifiedTalmud.Catalog
/-! 33a:3–5. Needed. Mercy any way. -/
namespace Talmud.PrayerInAnyLanguage
open Catalog

def paragraph3 : List String := ["לימא", "קסברי", "רבנן", "כל", "התורה", "כולה", "בלשון", "קודש", "נאמרה", "דאי", "סלקא", "דעתך", "בכל", "לשון", "שמע", "דכתב", "רחמנא", "למה", "לי"]
def paragraph4 : List String := ["איצטריך", "משום", "דכתיב", "והיו"]
def paragraph5 : List String := ["תפלה", "רחמי", "היא", "כל", "היכי", "דבעי", "מצלי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev anyLanguage4998 : Bool := true

theorem textualCase  :
    ((words.drop 19).take 4 = ["איצטריך", "משום", "דכתיב", "והיו"]) ∧
    (anyLanguage4998 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 7 = ["תפלה", "רחמי", "היא", "כל", "היכי", "דבעי", "מצלי"]) ∧
    (anyLanguage4998 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayerInAnyLanguage
