import VerifiedTalmud.Catalog
/-! 78a:22. Rav Naḥman is the speaker. His question concerns the shift between two categories of priest in Ezekiel. Rava is addressed here and answers on the next page. -/
namespace Talmud.NahmanAddressesRava
open Catalog

def words : List String := ["אמר", "ליה", "רב", "נחמן", "לרבא"]

abbrev address125 := («rav-nachman-b-yaakov»,«rava»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["אמר", "ליה", "רב", "נחמן"]) ∧
    (address125.1 = «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 1 = ["לרבא"]) ∧
    (address125.2 = «rava» ∧ address125.1 ≠ address125.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NahmanAddressesRava
