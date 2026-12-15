import VerifiedTalmud.Catalog
/-! 27a:7–8. The mnemonic יע"ל קג"ם has six letters, one for each case in which the halakha follows Abaye. Everyone agrees he is disqualified. The first flag is that he eats them for his appetite; the second that the ruling is agreed by all. -/
namespace Talmud.AbayeHalakhaAndTheAppetiteApostate
open Catalog

def paragraph7 : List String := ["והלכתא", "כוותיה", "דאביי", "ביע\"ל", "קג\"ם"]
def paragraph8 : List String := ["מומר", "אוכל", "נבילות", "לתיאבון", "דברי", "הכל", "פסול"]

def words : List String := paragraph7 ++ paragraph8
abbrev disqualified (eatsForAppetite : Bool) (allAgree : Bool) : Bool := eatsForAppetite && allAgree
abbrev abayeCases (letters : Nat) : Bool := decide (letters = 6)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["והלכתא", "כוותיה", "דאביי", "ביע\"ל", "קג\"ם"]) ∧
    (abayeCases 6 = true ∧ abayeCases 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 7 = ["מומר", "אוכל", "נבילות", "לתיאבון", "דברי", "הכל", "פסול"]) ∧
    (disqualified true true = true ∧ disqualified false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AbayeHalakhaAndTheAppetiteApostate
