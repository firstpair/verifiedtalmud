import VerifiedTalmud.Catalog
/-! 32b:6. In the first version Ravina asked Rav Aḥa son of Rava. Ravina is left unnamed because the catalog cannot tell which Ravina this is. The catalog’s rav-aha-b-rava is written רב אחא בר רבא. Some say Rav Aḥa son of Rava asked Rav Ashi why “it is a sherd” differs from “it is consecrated” or “it is ownerless”. -/
namespace Talmud.ItIsASherdInTheBillOfDivorce
open Catalog

def words : List String := ["איבעיא", "להו", "הרי", "הוא", "חרס", "מהו", "א\"ל", "רבינא", "לרב", "אחא", "בריה", "דרבא", "ואמרי", "לה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "מאי", "שנא", "מהרי", "הוא", "הקדש", "הרי", "הוא", "הפקר"]

abbrev asks (firstVersion : Bool) (p : Person) : Bool := if firstVersion then false else decide (p = «rav-aha-b-rava»)
abbrev asked (firstVersion : Bool) (p : Person) : Bool := if firstVersion then decide (p = «rav-aha-b-rava») else decide (p = «rav-ashi»)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 14).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 19).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 5 = ["רבינא", "לרב", "אחא", "בריה", "דרבא"]) ∧
    (asked true «rav-aha-b-rava» = true ∧ asks true «rav-aha-b-rava» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 8 = ["ואמרי", "לה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי"]) ∧
    (asks false «rav-aha-b-rava» = true ∧ asked false «rav-ashi» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItIsASherdInTheBillOfDivorce
