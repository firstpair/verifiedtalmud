import VerifiedTalmud.Catalog
/-! 22b:7. Abaye’s. The two groups are joined without the abbreviation marks, retaining the final mem. Each letter occurs once and each selects Abaye. The model assigns no ruling outside the mnemonic. -/
namespace Talmud.SixInitialsInFavorOfAbaye
open Catalog

def words : List String := ["והלכתא", "כוותיה", "דאביי", "ביע\"ל", "קג\"ם"]

abbrev initials : List Char := "יעלקגם".toList
abbrev ruledFor (initial : Char) := if initials.contains initial then some «abaye» else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["והלכתא", "כוותיה", "דאביי"]) ∧
    (initials.length = 6 ∧ ruledFor 'י' = some «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 2 = ["ביע\"ל", "קג\"ם"]) ∧
    (initials.Nodup ∧ initials.all (fun c => decide (ruledFor c = some «abaye»)) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixInitialsInFavorOfAbaye
