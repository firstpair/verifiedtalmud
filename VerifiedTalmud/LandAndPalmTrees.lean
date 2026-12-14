import VerifiedTalmud.Catalog
/-! 69b:3–4. The flag marks the wording “land and palm trees”; if he has none he must buy or redeem two. The first flag marks the wording “land with palm trees”, the second that palm trees stand on the land. -/
namespace Talmud.LandAndPalmTrees
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "ארעא", "ודיקלי", "חזינן", "אי", "אית", "ליה", "דיקלי", "יהיב", "ליה", "תרי", "דיקלי", "ואי", "לית", "ליה", "זבין", "ליה", "תרי", "דיקלי", "ואי", "משעבדי", "פריק", "ליה", "תרי", "דיקלי"]
def paragraph4 : List String := ["ארעא", "בדיקלי", "חזינן", "אי", "אית", "בה", "דיקלי", "יהיב", "ליה", "ואי", "לאו", "מקח", "טעות", "הוא", "ארעא", "בי", "דיקלי", "לית", "ליה", "דיקלי", "דחזיא", "לדיקלי", "קאמר", "ליה", "אמר", "ליה", "לבר", "מדיקלא", "פלניא", "חזינן", "אי", "דיקלא", "טבא", "הוא", "שיורי", "שייריה", "אי", "דיקלא", "בישא", "הוא", "כל", "שכן", "הנך"]

def words : List String := paragraph3 ++ paragraph4
def palmsOwed (saidAndPalms : Bool) : Nat := if saidAndPalms then 2 else 0
abbrev saleValid (saidWithPalms hasPalms : Bool) := !saidWithPalms || hasPalms

theorem textualCase  :
    ((words.drop 9).take 4 = ["יהיב", "ליה", "תרי", "דיקלי"]) ∧
    (palmsOwed true = 2 ∧ palmsOwed false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 35).take 5 = ["ואי", "לאו", "מקח", "טעות", "הוא"]) ∧
    (saleValid true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LandAndPalmTrees
