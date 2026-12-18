import VerifiedTalmud.Catalog
import VerifiedTalmud.SharedTermInTheThreeLists
/-! 57b:9. Read the two body cues separately and compare with the compiled paragraphs 10 and 12. The clarification in 11 does not supply a new heading. The first two body groups reverse entry and benefit. They share a headword even though they occupy different positions in the mnemonic. -/
namespace Talmud.FiveCuesForTheListsOnBerakhot
open Catalog

def words : List String := ["[הגו\"ף", "הגו\"ף", "מעי\"ן", "משיבי\"ן", "ומרחיבי\"ן", "סימן]:"]

abbrev cues1624 := words.take 5
abbrev body1624 := Talmud.SharedTermInTheThreeLists.paragraph10
abbrev mind1624 := Talmud.SharedTermInTheThreeLists.paragraph12
abbrev headings1624 := [body1624[2]?,body1624[14]?,body1624[24]?,mind1624[1]?,mind1624[11]?]

theorem textualCase  :
    ((words.drop 0).take 6 = ["[הגו\"ף", "הגו\"ף", "מעי\"ן", "משיבי\"ן", "ומרחיבי\"ן", "סימן]:"]) ∧
    (cues1624.length = 5 ∧ headings1624 = [some "לגוף",some "לגוף",some "מעין",some "משיבין",some "מרחיבין"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 6 = ["[הגו\"ף", "הגו\"ף", "מעי\"ן", "משיבי\"ן", "ומרחיבי\"ן", "סימן]:"]) ∧
    (headings1624.eraseDups.length + 1 = cues1624.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveCuesForTheListsOnBerakhot
