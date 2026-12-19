import VerifiedTalmud.Catalog
/-! 58a:1. At the level of the quoted mishna, use the time of withdrawal from the chamber to select the stated oath recipient. Replacement and an oath to the town coincide. Assume the townspeople already replaced the coins. Discovery and return are alternative ways to recover the same set, so at most two present sets result. Neither earns future credit. -/
namespace Talmud.TwoCollectionsOfShekels
open Catalog

def words : List String := ["נשבעין", "לגזברין", "ואם", "לאו", "נשבעין", "לבני", "העיר", "ובני", "העיר", "שוקלין", "אחרים", "תחתיהן", "נמצאו", "או", "שהחזירום", "הגנבים", "אלו", "ואלו", "שקלים", "הם", "ואין", "עולין", "להם", "לשנה", "הבאה"]

def context57bp18 : List String := ["שומר", "חנם", "אינו", "נשבע", "וכו':", "ורמינהו", "בני", "העיר", "ששלחו", "את", "שקליהן", "ונגנבו", "או", "שאבדו"]
def context57bp19 : List String := ["אם", "משנתרמה", "התרומה"]
inductive Recipient where
  | treasury | town
  deriving DecidableEq
def address (collected : Bool) := if collected then Recipient.treasury else Recipient.town
def replaceSet (collected : Bool) := !collected
def presentSets (found returned : Bool) := 1 + if found || returned then 1 else 0
def futureCredit (_ _ : Bool) : Nat := 0

theorem textualCase (collected : Bool) :
    ((words.drop 0).take 12 = ["נשבעין", "לגזברין", "ואם", "לאו", "נשבעין", "לבני", "העיר", "ובני", "העיר", "שוקלין", "אחרים", "תחתיהן"]) ∧
    (((context57bp18.drop 6).take 8 = ["בני", "העיר", "ששלחו", "את", "שקליהן", "ונגנבו", "או", "שאבדו"] ∧ (context57bp19.drop 0).take 3 = ["אם", "משנתרמה", "התרומה"]) ∧ ((address collected = .town ↔ replaceSet collected = true) ∧ (address collected = .treasury ↔ collected = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases collected <;> decide

theorem consequence (f r : Bool) :
    ((words.drop 12).take 4 = ["נמצאו", "או", "שהחזירום", "הגנבים"] ∧
     (words.drop 16).take 9 = ["אלו", "ואלו", "שקלים", "הם", "ואין", "עולין", "להם", "לשנה", "הבאה"]) ∧
    (presentSets f r ≤ 2 ∧ ((presentSets f r = 2 ∧ futureCredit f r = 0) ↔ f = true ∨ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.TwoCollectionsOfShekels
