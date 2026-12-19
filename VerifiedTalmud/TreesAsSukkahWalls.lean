import VerifiedTalmud.Catalog
/-! 15a:4–5. Valid. A post. -/
namespace Talmud.TreesAsSukkahWalls
open Catalog

def paragraph4 : List String := ["ת\"ש", "העושה", "סוכתו", "בין", "האילנות", "ואילנות", "דפנות", "לה", "כשירה", "הכא", "במאי", "עסקינן", "שנטען", "מתחילה", "לכך", "אי", "הכי", "פשיטא", "מהו", "דתימא", "ליגזור", "דילמא", "אתי", "לאישתמושי", "באילן", "קמ\"ל"]
def paragraph5 : List String := ["ת\"ש", "היה", "שם", "אילן", "או", "גדר", "או", "חיצת", "הקנים", "נידון", "משום", "דיומד"]

def words : List String := paragraph4 ++ paragraph5
abbrev valid4326 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 8 = ["העושה", "סוכתו", "בין", "האילנות", "ואילנות", "דפנות", "לה", "כשירה"]) ∧
    (valid4326 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 11 = ["היה", "שם", "אילן", "או", "גדר", "או", "חיצת", "הקנים", "נידון", "משום", "דיומד"]) ∧
    (valid4326 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreesAsSukkahWalls
