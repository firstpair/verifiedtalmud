import VerifiedTalmud.Catalog
/-! 16a:23. The first reading counts two bearers of wrath, the King of the universe and Ahasuerus. Two occasions for the earthly king’s anger are distinguished by Esther and Vashti. -/
namespace Talmud.TwoAccountsOfTheKingsWrath
open Catalog

def words : List String := ["וחמת", "המלך", "שככה", "שתי", "שכיכות", "הללו", "למה", "אחת", "של", "מלכו", "של", "עולם", "ואחת", "של", "אחשורוש", "ואמרי", "לה", "אחת", "של", "אסתר", "ואחת", "של", "ושתי"]

abbrev bearers136 := (words.drop 7).take 8
abbrev causes136 := words.drop 17

def inPassage (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((words.drop 14).take 1 = ["אחשורוש"]) else
  if p = «esther» then decide ((words.drop 19).take 1 = ["אסתר"]) else
  if p = «vashti» then decide ((words.drop 22).take 1 = ["ושתי"]) else
  false

theorem textualCase  :
    (inPassage «ahasuerus» = true ∧
     inPassage «esther» = true ∧
     inPassage «vashti» = true ∧
     (words.drop 3).take 4 = ["שתי", "שכיכות", "הללו", "למה"] ∧
     (words.drop 7).take 8 = ["אחת", "של", "מלכו", "של", "עולם", "ואחת", "של", "אחשורוש"]) ∧
    (bearers136.take 5 = ["אחת","של","מלכו","של","עולם"] ∧ bearers136.drop 5 = ["ואחת","של","אחשורוש"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ahasuerus» = true ∧
     inPassage «esther» = true ∧
     inPassage «vashti» = true ∧
     (words.drop 15).take 8 = ["ואמרי", "לה", "אחת", "של", "אסתר", "ואחת", "של", "ושתי"]) ∧
    (causes136.take 3 = ["אחת","של","אסתר"] ∧ causes136.drop 3 = ["ואחת","של","ושתי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAccountsOfTheKingsWrath
