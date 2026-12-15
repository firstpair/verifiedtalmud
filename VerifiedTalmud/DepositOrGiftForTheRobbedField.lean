import VerifiedTalmud.Catalog
/-! 15b:13–14. The flag marks Rav’s view. Rav calls the money a deposit, returned in full; Shmuel calls it a gift, nothing returned. He works the land and eats its produce, and when the owner comes his money is a deposit for Rav and a gift for Shmuel, so the two views together return the price once. -/
namespace Talmud.DepositOrGiftForTheRobbedField
open Catalog

def paragraph13 : List String := ["בין", "לרב", "דאמר", "פקדון", "בין", "לשמואל", "דאמר", "מתנה", "האי", "לארעא", "במאי", "קא", "נחית", "ופירות", "היכי", "אכיל"]
def paragraph14 : List String := ["סבר", "אנא", "איחות", "לארעא", "ואיעביד", "ואיכול", "בגויה", "כי", "היכי", "דהוה", "קא", "עביד", "איהו", "לכי", "אתי", "מריה", "דארעא", "זוזאי", "נהוו", "לרב", "דאמר", "פקדון", "פקדון", "לשמואל", "דאמר", "מתנה", "מתנה"]

def words : List String := paragraph13 ++ paragraph14
abbrev refund (ravView : Bool) (paid : Nat) : Nat := if ravView then paid else 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["לרב", "דאמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["לשמואל", "דאמר"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 8 = ["בין", "לרב", "דאמר", "פקדון", "בין", "לשמואל", "דאמר", "מתנה"]) ∧
    (refund true p = p ∧ refund false p = 0) := by
  refine ⟨by decide, ?_⟩
  simp [refund]

theorem consequence (p : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 6 = ["זוזאי", "נהוו", "לרב", "דאמר", "פקדון", "פקדון"]) ∧
    (refund true p + refund false p = p) := by
  refine ⟨by decide, ?_⟩
  simp [refund]

end Talmud.DepositOrGiftForTheRobbedField
