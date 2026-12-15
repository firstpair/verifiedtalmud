import VerifiedTalmud.Catalog
/-! 26b:26. The first tenant farmer stole a kav of barley. The incident gives no universal minimum. Compare the predicates applied to the two farmers without assuming equal monetary values. -/
namespace Talmud.TheTwoFarmersOfRavZevid
open Catalog

def words : List String := ["איכריה", "דרב", "זביד", "חד", "גנב", "קבא", "דשערי", "ופסליה", "וחד", "גנב", "קיבורא", "דאהיני", "ופסליה"]

abbrev barley := (words.drop 5).take 2
abbrev dates := (words.drop 10).take 2
abbrev rulings := [words[7]?,words[12]?]

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 1).take 2 = ["דרב", "זביד"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     (words.drop 0).take 8 = ["איכריה", "דרב", "זביד", "חד", "גנב", "קבא", "דשערי", "ופסליה"]) ∧
    (barley = ["קבא","דשערי"] ∧ rulings.head? = some (some "ופסליה")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zevid» = true ∧
     (words.drop 8).take 5 = ["וחד", "גנב", "קיבורא", "דאהיני", "ופסליה"]) ∧
    (dates = ["קיבורא","דאהיני"] ∧ dates ≠ barley ∧ rulings = [some "ופסליה",some "ופסליה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoFarmersOfRavZevid
