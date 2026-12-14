import VerifiedTalmud.Catalog
/-! 7a:5. The flags mark that it is the halakha and that it is taught publicly. Rav said both. Rav Adda bar Ahava is not named: the catalog has two entries for him. A ruling issued publicly is not a mere private stringency, so the Neharde’a practice is hard to defend; without the halakha there is no public ruling at all. -/
namespace Talmud.HalakhaAndPublicRuling
open Catalog

def words : List String := ["ולרב", "אדא", "בר", "אהבה", "אמר", "רב", "דאמר", "הלכה", "ומורין", "כן", "מאי", "איכא", "למימר"]

abbrev publicRuling (isHalakha instructedSo : Bool) : Bool := isHalakha && instructedSo

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 3 = ["אמר", "רב", "דאמר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 3 = ["הלכה", "ומורין", "כן"]) ∧
    (publicRuling true true = true ∧ publicRuling h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 3 = ["מאי", "איכא", "למימר"]) ∧
    (publicRuling false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.HalakhaAndPublicRuling
