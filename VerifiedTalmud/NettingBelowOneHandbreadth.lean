import VerifiedTalmud.Catalog
/-! 125b:12–13. Below one handbreadth away from a hole, consider the two suggested routes to impurity above the covering. Combine Abaye’s treatment of the netting with the denial that concealed impurity penetrates upward. -/
namespace Talmud.NettingBelowOneHandbreadth
open Catalog

def paragraph12 : List String := ["אמר", "אביי", "לעולם", "למטה", "מטפח", "ודקאמרת", "מת", "בכסותו", "הוא", "מת", "בכסותו", "מבטל", "ליה", "האי", "לא", "מבטל", "ליה"]
def paragraph13 : List String := ["ותהוי", "כטומאה", "טמונה", "בוקעת", "ועולה", "קסבר", "רבי", "יוסי", "טומאה", "טמונה", "אינה", "בוקעת"]

def words : List String := paragraph12 ++ paragraph13
abbrev reachesAbove (treatedAsClothing penetrates : Bool) := treatedAsClothing || penetrates

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 23).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["אמר", "אביי", "לעולם", "למטה", "מטפח"] ∧
     (words.drop 9).take 8 = ["מת", "בכסותו", "מבטל", "ליה", "האי", "לא", "מבטל", "ליה"]) ∧
    (reachesAbove true p ≠ reachesAbove false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 5 = ["ותהוי", "כטומאה", "טמונה", "בוקעת", "ועולה"] ∧
     (words.drop 22).take 7 = ["קסבר", "רבי", "יוסי", "טומאה", "טמונה", "אינה", "בוקעת"]) ∧
    (reachesAbove false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NettingBelowOneHandbreadth
