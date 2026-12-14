import VerifiedTalmud.Catalog
/-! 57b:1–2. The flags mark Rabbi Meir’s view and that the case is two adjacent cities. Rabbi Meir gives every city an enclosure; the second clause adds it for two cities on other views too. The flags are as before. The Gemara asks why the rule for two cities is needed if the first clause already gives an enclosure; without either flag there is none. -/
namespace Talmud.EnclosureGivenToTheCity
open Catalog

def paragraph1 : List String := ["הא", "מני", "ר'", "מאיר", "היא"]
def paragraph2 : List String := ["אי", "רבי", "מאיר", "היא", "הא", "תני", "ליה", "רישא", "נותנין", "קרפף", "לעיר", "דברי", "רבי", "מאיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev hasEnclosure (meirView twoCities : Bool) : Bool := meirView || twoCities

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 4 = ["הא", "מני", "ר'", "מאיר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 6 = ["נותנין", "קרפף", "לעיר", "דברי", "רבי", "מאיר"]) ∧
    (hasEnclosure true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 8 = ["אי", "רבי", "מאיר", "היא", "הא", "תני", "ליה", "רישא"]) ∧
    (hasEnclosure false false = false ∧ hasEnclosure m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EnclosureGivenToTheCity
