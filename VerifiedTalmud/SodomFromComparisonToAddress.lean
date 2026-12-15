import VerifiedTalmud.Catalog
/-! 60a:25. The prefixed kaf marks the comparison. Check the form in the quoted paragraph. The prophetic reply uses the unprefixed name in direct address after the comparison. -/
namespace Talmud.SodomFromComparisonToAddress
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "מאי", "קראה", "דכתיב", "(ישעיהו", "א,", "ט)", "כמעט", "כסדום", "היינו", "לעמורה", "דמינו", "מאי", "אהדר", "להו", "נביא", "שמעו", "דבר", "יי'", "קציני", "סדום", "וגו'"]

abbrev comparison := words.contains "כסדום"
abbrev address := words.contains "סדום"

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 5 = ["כמעט", "כסדום", "היינו", "לעמורה", "דמינו"]) ∧
    (comparison = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 4 = ["מאי", "אהדר", "להו", "נביא"] ∧
     (words.drop 21).take 3 = ["קציני", "סדום", "וגו'"]) ∧
    (address = true ∧ words.idxOf "כסדום" < words.idxOf "סדום") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SodomFromComparisonToAddress
