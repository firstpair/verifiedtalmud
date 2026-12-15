import VerifiedTalmud.Catalog
/-! 100b:11–13. Count half shares of offspring value. True denotes the seller’s assertion met with silence, false denotes mutual uncertainty. Apply the same two allocations to the baraita’s two examples. -/
namespace Talmud.BirthDisputeAndTwoResponses
open Catalog

def paragraph11 : List String := ["לא", "ס\"ד", "דתניא", "המחליף", "פרה", "בחמור", "וילדה", "וכן", "המוכר", "שפחתו", "וילדה"]
def paragraph12 : List String := ["זה", "אומר", "ברשותי", "וזה", "שותק", "זכה"]
def paragraph13 : List String := ["זה", "אומר", "איני", "יודע", "וזה", "אומר", "איני", "יודע", "יחלוקו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev sellerUnits (claimSilent : Bool) : Nat := if claimSilent then 2 else 1
abbrev buyerUnits (claimSilent : Bool) : Nat := if claimSilent then 0 else 1

theorem textualCase (c : Bool) :
    ((words.drop 11).take 6 = ["זה", "אומר", "ברשותי", "וזה", "שותק", "זכה"] ∧
     (words.drop 17).take 9 = ["זה", "אומר", "איני", "יודע", "וזה", "אומר", "איני", "יודע", "יחלוקו"]) ∧
    (sellerUnits c > buyerUnits c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 3).take 8 = ["המחליף", "פרה", "בחמור", "וילדה", "וכן", "המוכר", "שפחתו", "וילדה"] ∧
     (words.drop 25).take 1 = ["יחלוקו"]) ∧
    (sellerUnits c + buyerUnits c = 2) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BirthDisputeAndTwoResponses
