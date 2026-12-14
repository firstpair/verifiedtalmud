import VerifiedTalmud.Catalog
/-! 55a:10–11. “A pure place” cannot mean free of all impurity, which was already required; it means a place from which lepers are excluded, whatever the second flag. The Israelite camp: zavim may enter it, but a place open to lepers is unfit whatever the zav status. -/
namespace Talmud.PurePlaceForBreastAndThigh
open Catalog

def paragraph10 : List String := ["גמ׳", "ת\"ר", "(ויקרא", "י,", "יד)", "את", "חזה", "התנופה", "ואת", "שוק", "התרומה", "תאכלו", "במקום", "טהור", "אמר", "רבי", "נחמיה", "וכי", "ראשונים", "בטומאה", "אכלום"]
def paragraph11 : List String := ["אלא", "טהור", "מכלל", "שהוא", "טמא", "טהור", "מטומאת", "מצורע", "וטמא", "מטומאת", "זב", "ואיזה", "זה", "זה", "מחנה", "ישראל"]

def words : List String := paragraph10 ++ paragraph11
abbrev placeFit (lepersExcluded zavExcluded : Bool) := lepersExcluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 14).take 3 = ["אמר", "רבי", "נחמיה"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 17).take 4 = ["וכי", "ראשונים", "בטומאה", "אכלום"]) ∧
    (placeFit true z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (z : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 26).take 6 = ["טהור", "מטומאת", "מצורע", "וטמא", "מטומאת", "זב"]) ∧
    (placeFit false z = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.PurePlaceForBreastAndThigh
