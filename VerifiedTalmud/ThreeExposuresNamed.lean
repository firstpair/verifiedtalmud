import VerifiedTalmud.Catalog
/-! 24a:17. The statements are numbered in the order of the paragraph. Rav Ḥisda joins two verses of Isaiah; Shmuel and Rav Sheshet cite one verse each. -/
namespace Talmud.ThreeExposuresNamed
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "שוק", "באשה", "ערוה", "שנאמר", "(ישעיהו", "מז,", "ב)", "גלי", "שוק", "עברי", "נהרות", "וכתיב", "(ישעיהו", "מז,", "ג)", "תגל", "ערותך", "וגם", "תראה", "חרפתך", "אמר", "שמואל", "קול", "באשה", "ערוה", "שנא'", "(שיר", "השירים", "ב,", "יד)", "כי", "קולך", "ערב", "ומראך", "נאוה", "אמר", "רב", "ששת", "שער", "באשה", "ערוה", "שנא'", "(שיר", "השירים", "ד,", "א)", "שערך", "כעדר", "העזים:"]

def taught (n : Nat) : Person := if n = 0 then «rav-chisda» else if n = 1 then «shmuel-(amora)» else «rav-sheshet»

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 23).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-sheshet» then decide ((words.drop 39).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 4 = ["שוק", "באשה", "ערוה", "שנאמר"]) ∧
    (taught 0 = «rav-chisda» ∧ taught 1 = «shmuel-(amora)» ∧ taught 2 = «rav-sheshet») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h s t : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 25).take 3 = ["קול", "באשה", "ערוה"]) ∧
    (h = 2 → s = 1 → t = 1 → h + s + t = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeExposuresNamed
