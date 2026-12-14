import VerifiedTalmud.Catalog
/-! 80b:3–5. The flags record permission to kill the cat and permission to keep it. The flags record a claim of theft and a duty to return the hide. The answer given here removes both. -/
namespace Talmud.CatMayBeKilled
open Catalog

def paragraph3 : List String := ["אדהכי", "והכי", "אתא", "שונרא", "קטעיה", "לידא", "דינוקא", "נפק", "רב", "ודרש", "חתול", "מותר", "להורגו", "ואסור", "לקיימו", "ואין", "בו", "משום", "גזל", "ואין", "בו", "משום", "השב", "אבידה", "לבעלים"]
def paragraph4 : List String := ["וכיון", "דאמרת", "מותר", "להורגו", "מאי", "ניהו", "תו", "אסור", "לקיימו", "מהו", "דתימא", "מותר", "להורגו", "איסורא", "ליכא", "קמ\"ל"]
def paragraph5 : List String := ["אמרי", "וכיון", "דאמרת", "אין", "בו", "משום", "גזל", "מאי", "ניהו", "תו", "אין", "בו", "משום", "השב", "אבידה", "לבעלים", "אמר", "רבינא", "לעורו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev status (kill keep : Bool) := kill && !keep
abbrev returnDuty (theft lostHide : Bool) := theft || lostHide

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 3 = ["נפק", "רב", "ודרש"]) else
  false

theorem textualCase (k p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["חתול", "מותר", "להורגו", "ואסור", "לקיימו"]) ∧
    (status k p = true ↔ k = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases p <;> decide

theorem consequence (t h : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 44).take 4 = ["אין", "בו", "משום", "גזל"] ∧
     (words.drop 59).take 1 = ["לעורו"]) ∧
    (returnDuty t h = false ↔ t = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> decide

end Talmud.CatMayBeKilled
