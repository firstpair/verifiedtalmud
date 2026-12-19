import VerifiedTalmud.Catalog
/-! 33b:1–3. Sold. Plowing. -/
namespace Talmud.SoldForPlowing
open Catalog

def paragraph1 : List String := ["כיון", "דמשעבד", "ליה", "לניזק", "לאו", "כל", "כמיניה", "א\"ל", "אינו", "מכור"]
def paragraph2 : List String := ["והתניא", "מכרו", "מכור", "חוזר", "וגובהו", "וכי", "מאחר", "שחוזר", "וגובהו", "למה", "מכור", "לרידיא"]
def paragraph3 : List String := ["ש\"מ", "לוה", "ומוכר", "מטלטלין", "ב\"ד", "גובין", "לו", "מהם", "שאני", "התם", "דכמאן", "דעשאו", "אפותיקי", "דמי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev sold5207 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 2 = ["מכרו", "מכור"]) ∧
    (sold5207 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 3 = ["למה", "מכור", "לרידיא"]) ∧
    (sold5207 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoldForPlowing
