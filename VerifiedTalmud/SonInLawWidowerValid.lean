import VerifiedTalmud.Catalog
/-! 128a:9–10. Invalid. The flag says whether status restored; valid. -/
namespace Talmud.SonInLawWidowerValid
open Catalog

def paragraph9 : List String := ["מיתיבי", "היה", "יודע", "לו", "בעדות", "עד", "שלא", "נעשה", "חתנו", "ונעשה", "חתנו", "פיקח", "ונתחרש", "פיתח", "ונסתמא", "שפוי", "ונשתטה", "פסול"]
def paragraph10 : List String := ["אבל", "היה", "יודע", "לו", "בעדות", "עד", "שלא", "נעשה", "חתנו", "ונעשה", "חתנו", "ומתה", "בתו", "פיקח", "ונתחרש", "וחזר", "ונתפקח", "פיתח", "ונסתמא", "וחזר", "ונתפתח", "שפוי", "ונשתטה", "וחזר", "ונשתפה", "כשר"]

def words : List String := paragraph9 ++ paragraph10
abbrev valid4842 (restored : Bool) : Bool := restored

theorem textualCase  :
    ((words.drop 9).take 4 = ["ונעשה", "חתנו", "פיקח", "ונתחרש"]) ∧
    (valid4842 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 4 = ["ונעשה", "חתנו", "ומתה", "בתו"]) ∧
    (valid4842 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonInLawWidowerValid
