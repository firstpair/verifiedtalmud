import VerifiedTalmud.Catalog
/-! 17b:13. Read the lamed as directing Ravina’s question to Rava. Leave the numbered Ravina identities unresolved. The final word introduces writing the bill. The conditions and response continue on the next folio. -/
namespace Talmud.RavinaAddressesRavaAtTheFolioBreak
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "לרבא", "כתביה"]

abbrev exchange := (words.drop 2).take 2
abbrev reportedCase := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["אמר", "ליה", "רבינא", "לרבא"]) ∧
    (exchange = ["רבינא","לרבא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 2 = ["לרבא", "כתביה"]) ∧
    (reportedCase = ["כתביה"] ∧ reportedCase.length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinaAddressesRavaAtTheFolioBreak
