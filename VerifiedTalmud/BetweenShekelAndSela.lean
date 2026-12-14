import VerifiedTalmud.Catalog
/-! 21b:1–2. Let s be what was said and e a positive excess. Take a shekel as two dinars and a sela as four. -/
namespace Talmud.BetweenShekelAndSela
open Catalog

def paragraph1 : List String := ["מי", "דמי", "גבי", "צונן", "צדיקים", "אומרים", "מעט", "ועושין", "הרבה"]
def paragraph2 : List String := ["הכא", "ספיקא", "הוא", "דלמא", "פחות", "מסלע", "ויותר", "על", "שקל", "קאמר", "וזירוזין", "הוי", "או", "דלמא", "דווקא", "קאמר", "ונידרא", "הוי", "תיבעי"]

def words : List String := paragraph1 ++ paragraph2


theorem textualCase (s e : Nat) :
    ((words.drop 5).take 4 = ["אומרים", "מעט", "ועושין", "הרבה"]) ∧
    (0 < e → s + e ≠ s ∧ s < s + e) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k l x : Nat) :
    ((words.drop 13).take 5 = ["פחות", "מסלע", "ויותר", "על", "שקל"]) ∧
    (k = 2 → l = 4 → k < x → x < l → x = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BetweenShekelAndSela
