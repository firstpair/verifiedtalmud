import VerifiedTalmud.Catalog
/-! 46b:3. The flags mark a sharecropper, an estate whose sharecroppers customarily take everything when the owner is away, and three years of use. Three years of use establish possession, but not for such a sharecropper. Rabbi Yoḥanan limits the mishna to sharecroppers of family estates, who traditionally consumed the whole yield in the owner’s absence, so eating it all proves nothing. -/
namespace Talmud.SharecropperOfAFamilyEstate
open Catalog

def words : List String := ["אריס", "אין", "לו", "חזקה:", "אמאי", "עד", "האידנא", "פלגא", "והשתא", "כולה", "א\"ר", "יוחנן", "באריסי", "בתי", "אבות"]

abbrev hasPresumption (sharecropper familyEstate threeYears : Bool) : Bool := threeYears && !(sharecropper && familyEstate)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["אמאי", "עד", "האידנא", "פלגא", "והשתא", "כולה"]) ∧
    (hasPresumption true true t = false ∧ hasPresumption false f true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 4 = ["יוחנן", "באריסי", "בתי", "אבות"]) ∧
    (hasPresumption true false true = true ∧ hasPresumption true true x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.SharecropperOfAFamilyEstate
