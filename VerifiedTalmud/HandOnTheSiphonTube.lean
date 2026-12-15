import VerifiedTalmud.Catalog
/-! 72b:9. The first flag marks a gentile resting his hand on the large tube, the second a stream connecting the tube to the barrel. He touched the tube while the wine flowed. Because the stream joins the wine in the barrel to the tube, Rava forbade all of it. -/
namespace Talmud.HandOnTheSiphonTube
open Catalog

def words : List String := ["ההוא", "גברא", "דאסיק", "חמרא", "בגישתא", "ובת", "גישתא", "אתא", "עובד", "כוכבים", "אנח", "ידיה", "אגישתא", "אסריה", "רבא", "לכוליה", "חמרא"]

abbrev allForbidden (gentileTouched connectedStream : Bool) : Bool := gentileTouched && connectedStream

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["אתא", "עובד", "כוכבים", "אנח", "ידיה", "אגישתא"]) ∧
    (allForbidden true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["אסריה", "רבא", "לכוליה", "חמרא"]) ∧
    (allForbidden g true = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.HandOnTheSiphonTube
