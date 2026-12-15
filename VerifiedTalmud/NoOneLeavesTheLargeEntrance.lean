import VerifiedTalmud.Catalog
/-! 10b:9–11. The first flag marks a small entrance that shortens the walk, the second that the large entrance is open. People do not leave a large entrance for a small one unless it saves them walking. In their case the breach near the entrance shortens the walk, so people use it; the board here saves no walking. -/
namespace Talmud.NoOneLeavesTheLargeEntrance
open Catalog

def paragraph9 : List String := ["וליחוש", "דלמא", "שביק", "פיתחא", "רבה", "ועייל", "בפיתחא", "זוטא", "אמר", "רב", "אדא", "בר", "מתנה", "חזקה", "אין", "אדם", "מניח", "פתח", "גדול", "ונכנס", "בפתח", "קטן"]
def paragraph10 : List String := ["ומאי", "שנא", "מדרבי", "אמי", "ודרבי", "אסי"]
def paragraph11 : List String := ["התם", "קא", "ממעט", "בהילוכא", "הכא", "לא", "קא", "ממעט", "בהילוכא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev entersSmall (shortensWalk largeOpen : Bool) : Bool := shortensWalk || !largeOpen

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 8).take 5 = ["אמר", "רב", "אדא", "בר", "מתנה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 24).take 2 = ["מדרבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 26).take 2 = ["ודרבי", "אסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 13).take 9 = ["חזקה", "אין", "אדם", "מניח", "פתח", "גדול", "ונכנס", "בפתח", "קטן"]) ∧
    (entersSmall s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 28).take 9 = ["התם", "קא", "ממעט", "בהילוכא", "הכא", "לא", "קא", "ממעט", "בהילוכא"]) ∧
    (entersSmall true true = true ∧ entersSmall false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoOneLeavesTheLargeEntrance
