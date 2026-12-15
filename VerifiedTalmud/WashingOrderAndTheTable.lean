import VerifiedTalmud.Catalog
/-! 46b:8–11. Use the greatest and least as the two endpoints of a group with distinct ranks in the described custom. Treat the arrival of water at the senior as the transition. While others wash it has reached him exactly in the opening round. -/
namespace Talmud.WashingOrderAndTheTable
open Catalog

def paragraph8 : List String := ["מים", "ראשונים", "מהיכן", "מתחילין", "אמר", "ליה", "מן", "הגדול"]
def paragraph9 : List String := ["ישב", "גדול", "וישמור", "ידיו", "עד", "שנוטלין", "כולן", "א\"ל", "לאלתר", "מייתו", "תכא", "קמיה"]
def paragraph10 : List String := ["מים", "אחרונים", "מהיכן", "מתחילין", "אמר", "ליה", "מן", "הקטן"]
def paragraph11 : List String := ["וגדול", "יתיב", "וידיו", "מזוהמות", "עד", "שנוטלין", "כולן", "א\"ל", "לא", "מסלקי", "תכא", "מקמיה", "עד", "דנמטי", "מיא", "לגביה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev starts (beforeMeal senior : Bool) := beforeMeal == senior
abbrev tablePresent (beforeMeal reached : Bool) := beforeMeal == reached

theorem textualCase (s : Bool) :
    ((words.drop 0).take 8 = ["מים", "ראשונים", "מהיכן", "מתחילין", "אמר", "ליה", "מן", "הגדול"] ∧
     (words.drop 20).take 8 = ["מים", "אחרונים", "מהיכן", "מתחילין", "אמר", "ליה", "מן", "הקטן"]) ∧
    (starts true s = !starts false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (opening : Bool) :
    ((words.drop 16).take 4 = ["לאלתר", "מייתו", "תכא", "קמיה"] ∧
     (words.drop 36).take 8 = ["לא", "מסלקי", "תכא", "מקמיה", "עד", "דנמטי", "מיא", "לגביה"]) ∧
    (tablePresent opening (starts opening true) = true) := by
  refine ⟨by decide, ?_⟩
  cases opening <;> decide

end Talmud.WashingOrderAndTheTable
