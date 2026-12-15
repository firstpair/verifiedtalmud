import VerifiedTalmud.Catalog
/-! 13b:20–21. One baraita says dipping the finger renders it piggul, another that it does not. The flags mark the Rabbis’ view and an inner sin offering. The second follows Rabbi Shimon (bar Yoḥai, the Tanna), for whom it does not. -/
namespace Talmud.DippingTheFingerRabbisAndRabbiShimon
open Catalog

def paragraph20 : List String := ["לימא", "כתנאי", "דתני", "חדא", "טבילת", "אצבע", "מפגלת", "בחטאת", "ותניא", "אידך", "לא", "מפגלת", "ולא", "מתפגלת", "מאי", "לאו", "תנאי", "היא"]
def paragraph21 : List String := ["לא", "הא", "רבנן", "הא", "רבי", "שמעון"]

def words : List String := paragraph20 ++ paragraph21
abbrev piggulByDip (rabbisView innerSinOffering : Bool) : Bool := rabbisView && innerSinOffering

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["טבילת", "אצבע", "מפגלת", "בחטאת"]) ∧
    (piggulByDip true true = true ∧ piggulByDip r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 6 = ["לא", "הא", "רבנן", "הא", "רבי", "שמעון"]) ∧
    (piggulByDip false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DippingTheFingerRabbisAndRabbiShimon
