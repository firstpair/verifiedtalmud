import VerifiedTalmud.Catalog
/-! 98b:11–12. The flags mark a permitted majority and a mixture of the same kind. By Torah law a mixture of the same kind is nullified in a majority; the larger ratios are learned only as a stringency. The flags mark sacrificial food and the case of the nazirite’s ram. Elsewhere in sacrificial food the taste of a forbidden item counts as the item itself; Rava says the verse teaches that here, by the nazirite’s ram, it is permitted. Ordinary food is outside this rule. -/
namespace Talmud.TasteLikeSubstanceInSacredFood
open Catalog

def paragraph11 : List String := ["אטו", "אנן", "לקולא", "גמרינן", "לחומרא", "גמרינן", "דמדאורייתא", "ברובא", "בטיל"]
def paragraph12 : List String := ["רבא", "אמר", "לא", "נצרכא", "אלא", "לטעם", "כעיקר", "דבקדשים", "אסור", "קא", "משמע", "לן", "דהכא", "שרי"]

def words : List String := paragraph11 ++ paragraph12
abbrev torahNullifies (permittedMajority sameKind : Bool) : Bool := permittedMajority && sameKind
abbrev tasteForbids (sacred nazirsRam : Bool) : Bool := sacred && !nazirsRam

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 3 = ["רבא", "אמר", "לא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 3 = ["דמדאורייתא", "ברובא", "בטיל"]) ∧
    (torahNullifies true true = true ∧ torahNullifies false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["לטעם", "כעיקר", "דבקדשים", "אסור"]) ∧
    (tasteForbids true false = true ∧ tasteForbids true true = false ∧ tasteForbids false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TasteLikeSubstanceInSacredFood
