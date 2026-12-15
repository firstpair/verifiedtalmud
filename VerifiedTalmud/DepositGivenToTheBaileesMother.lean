import VerifiedTalmud.Catalog
/-! 42a:12–13. The flags mark that the bailee gave the money to his mother and that it was stolen from her chest. Rava asks how judges should rule when both hold. Same flags. One would tell the bailee to pay only if it was stolen after he handed it on. -/
namespace Talmud.DepositGivenToTheBaileesMother
open Catalog

def paragraph12 : List String := ["ההוא", "גברא", "דאפקיד", "זוזי", "גבי", "חבריה", "אשלמינהו", "לאימיה", "ואותבינהו", "בקרטליתא", "ואיגנוב", "אמר", "רבא", "היכי", "נדיינו", "דייני", "להאי", "דינא"]
def paragraph13 : List String := ["נימא", "ליה", "לדידיה", "זיל", "שלים", "אמר"]

def words : List String := paragraph12 ++ paragraph13
abbrev claimOnBailee (gaveToMother stolen : Bool) : Bool := gaveToMother && stolen

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["אשלמינהו", "לאימיה", "ואותבינהו", "בקרטליתא", "ואיגנוב"]) ∧
    (claimOnBailee g s = true ↔ g = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (g s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 5 = ["נימא", "ליה", "לדידיה", "זיל", "שלים"]) ∧
    (claimOnBailee g s = true → s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.DepositGivenToTheBaileesMother
