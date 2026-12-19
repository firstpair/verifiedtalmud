import VerifiedTalmud.Catalog
/-! 40b:8. The continuation concerns an unspecified request to write a gift. Hold explicit concealment and explicit publicity fixed, comparing Ravina with Rav Ashi. The decision adopts Rav Ashi’s caution in the silent case. This concerns suspicion of concealment alone. -/
namespace Talmud.SilenceAboutPublicationOfAGift
open Catalog

def words : List String := ["איבעיא", "להו"]

def context41ap1 : List String := ["סתמא", "מאי", "רבינא", "אמר", "לא", "חיישינן", "רב", "אשי", "אמר", "חיישינן", "והלכתא", "חיישינן:"]
inductive Instruction where
  | hidden | silent | announced
  deriving DecidableEq
def suspect (cautious : Bool) : Instruction → Bool
  | .hidden => true
  | .silent => cautious
  | .announced => false
def ruling (i : Instruction) := i != .announced
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context41ap1.drop 2).take 4 = ["רבינא", "אמר", "לא", "חיישינן"]) else
  if p = «rav-ashi» then decide ((context41ap1.drop 6).take 4 = ["רב", "אשי", "אמר", "חיישינן"]) else
  false

theorem textualCase (i : Instruction) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 2 = ["איבעיא", "להו"]) ∧
    (((context41ap1.drop 0).take 2 = ["סתמא", "מאי"]) ∧ (suspect false i ≠ suspect true i ↔ i = .silent)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Instruction) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 2 = ["איבעיא", "להו"]) ∧
    (((context41ap1.drop 0).take 2 = ["סתמא", "מאי"] ∧ (context41ap1.drop 10).take 2 = ["והלכתא", "חיישינן:"]) ∧ (ruling i = suspect true i ∧ (ruling i = false ↔ i = .announced))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SilenceAboutPublicationOfAGift
