import VerifiedTalmud.Catalog
/-! 45a:24. Rav’s clarification on 45b:1 assumes a new act of acquisition in adulthood before divorce by a writ alone. In this account the two steps are cumulative. The earlier bond alone does not supply the later acquisition. -/
namespace Talmud.RavClarifiesLaterDivorce
open Catalog

def words : List String := ["אמר", "רב", "הכי", "קאמר"]

def context45bp1 : List String := ["לכשיגדיל", "יבעול", "ויתן", "גט"]
def getAlone (adult laterAcquisition : Bool) := adult && laterAcquisition

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "הכי", "קאמר"]) ∧
    ((context45bp1.drop 0).take 4 = ["לכשיגדיל", "יבעול", "ויתן", "גט"] ∧ (getAlone true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (adult : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "הכי", "קאמר"]) ∧
    ((context45bp1.drop 0).take 4 = ["לכשיגדיל", "יבעול", "ויתן", "גט"] ∧ (getAlone adult false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases adult <;> decide

end Talmud.RavClarifiesLaterDivorce
