import VerifiedTalmud.Catalog
/-! 11b:7. Each list has four entries. The third Persian name opens the Babylonian list. Compare the names as given in the aligned translation without identifying festivals beyond those labels. -/
namespace Talmud.TheSharedFestivalOfTheTwoLists
open Catalog

def words : List String := ["הני", "דרומאי", "ודפרסאי", "מאי", "מוטרדי", "וטוריסקי", "מוהרנקי", "ומוהרין", "הני", "דפרסאי", "ודרומאי", "דבבלאי", "מאי", "מוהרנקי", "ואקניתי'", "בחנוני", "ועשר", "באדר"]

abbrev persia517 := ["Mutredei","Turyaskei","Moharnekei","Moharin"]
abbrev babylon517 := ["Moharnekei","Akenitei","Behanunei","tenth of Adar"]

theorem textualCase  :
    ((words.drop 4).take 4 = ["מוטרדי", "וטוריסקי", "מוהרנקי", "ומוהרין"] ∧
     (words.drop 13).take 5 = ["מוהרנקי", "ואקניתי'", "בחנוני", "ועשר", "באדר"]) ∧
    (persia517.length = 4 ∧ babylon517.length = 4 ∧ persia517[2]? = babylon517.head?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["הני", "דפרסאי", "ודרומאי", "דבבלאי", "מאי"] ∧
     (words.drop 13).take 5 = ["מוהרנקי", "ואקניתי'", "בחנוני", "ועשר", "באדר"]) ∧
    (persia517.filter (fun x => babylon517.contains x) = ["Moharnekei"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSharedFestivalOfTheTwoLists
