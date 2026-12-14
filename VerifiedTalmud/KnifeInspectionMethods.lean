import VerifiedTalmud.Catalog
/-! 17b:8. Number the four methods in order of mention as sunlight, water, the tip of the tongue and a hair. The first two methods are attributed to places, not to named persons. -/
namespace Talmud.KnifeInspectionMethods
open Catalog

def words : List String := ["במערבא", "בדקי", "לה", "בשימשא", "בנהרדעא", "בדקו", "לה", "במיא", "רב", "ששת", "בדק", "לה", "בריש", "לישניה", "רב", "אחא", "בר", "יעקב", "בדק", "לה", "בחוט", "השערה"]

abbrev method (p : Person) : Nat := if p = «rav-sheshet» then 3 else if p = «rav-aha-b-yaakov» then 4 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 9).take 1 = ["ששת"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 15).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 8).take 14 = ["רב", "ששת", "בדק", "לה", "בריש", "לישניה", "רב", "אחא", "בר", "יעקב", "בדק", "לה", "בחוט", "השערה"]) ∧
    (method «rav-sheshet» = 3 ∧ method «rav-aha-b-yaakov» = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 8 = ["במערבא", "בדקי", "לה", "בשימשא", "בנהרדעא", "בדקו", "לה", "במיא"]) ∧
    (method «rav-sheshet» ≠ method «rav-aha-b-yaakov» ∧ 2 < method «rav-sheshet» ∧ 2 < method «rav-aha-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnifeInspectionMethods
