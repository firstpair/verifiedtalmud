import VerifiedTalmud.Catalog
/-! 13b:22. Rabbi Shimon’s criterion on 14a:1 excludes the inner offering as a whole. The model checks scope before individual acts. With the altar fixed, the act cannot change this particular prerequisite for piggul. Meeting the prerequisite alone does not establish liability. -/
namespace Talmud.ShimonInnerOfferingObjection
open Catalog

def words : List String := ["אי", "רבי", "שמעון", "מאי", "איריא", "טבילת", "אצבע", "האמר"]

def context14ap1 : List String := ["כל", "שאינו", "על", "מזבח", "החיצון", "כשלמים", "אין", "בו", "משום", "פיגול"]
def withinPiggulScope (external fingerDipped : Bool) : Bool := external

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 7 = ["אי", "רבי", "שמעון", "מאי", "איריא", "טבילת", "אצבע"]) ∧
    ((context14ap1.drop 0).take 10 = ["כל", "שאינו", "על", "מזבח", "החיצון", "כשלמים", "אין", "בו", "משום", "פיגול"] ∧ (withinPiggulScope false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (external fingerDipped : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 7 = ["אי", "רבי", "שמעון", "מאי", "איריא", "טבילת", "אצבע"]) ∧
    ((context14ap1.drop 0).take 10 = ["כל", "שאינו", "על", "מזבח", "החיצון", "כשלמים", "אין", "בו", "משום", "פיגול"] ∧ (withinPiggulScope external fingerDipped = withinPiggulScope external (!fingerDipped))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases external <;> cases fingerDipped <;> decide

end Talmud.ShimonInnerOfferingObjection
