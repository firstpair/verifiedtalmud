import VerifiedTalmud.Catalog
/-! 93b:6. Match the consecutive terms of the three pairs in the Isaiah citation. Count only the six quality terms and exclude the introductory spirit formula. -/
namespace Talmud.TheThreePairsOfQualitiesInIsaiah
open Catalog

def words : List String := ["משיח", "דכתיב", "(ישעיהו", "יא,", "ב)", "ונחה", "עליו", "רוח", "ה'", "רוח", "חכמה", "ובינה", "רוח", "עצה", "וגבורה", "רוח", "דעת", "ויראת", "ה'", "וגו'", "וכתיב", "(ישעיהו", "יא,", "ג)", "והריחו", "ביראת", "ה'"]

abbrev pair64 (x : String) := ((words.drop (words.idxOf x + 1)).head?)
abbrev virtues64 := ["חכמה","ובינה","עצה","וגבורה","דעת","ויראת"]

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 2).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 9).take 9 = ["רוח", "חכמה", "ובינה", "רוח", "עצה", "וגבורה", "רוח", "דעת", "ויראת"]) ∧
    (pair64 "חכמה" = some "ובינה" ∧ pair64 "עצה" = some "וגבורה" ∧ pair64 "דעת" = some "ויראת") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 9).take 9 = ["רוח", "חכמה", "ובינה", "רוח", "עצה", "וגבורה", "רוח", "דעת", "ויראת"]) ∧
    (virtues64.Nodup ∧ virtues64.length = 6 ∧ virtues64.all (fun x => words.contains x) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreePairsOfQualitiesInIsaiah
