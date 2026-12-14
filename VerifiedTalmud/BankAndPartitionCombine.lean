import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 93b:9. Heights are in handbreadths. Heights are in handbreadths and the two are added. Ten is the required height. Ravina, who questions Rav Aḥa son of Rava here, is not modeled. -/
namespace Talmud.BankAndPartitionCombine
open Catalog

def words : List String := ["דרש", "מרימר", "גידוד", "חמשה", "ומחיצה", "חמשה", "מצטרפין", "אשכחיה", "רבינא", "לרב", "אחא", "בריה", "דרבא", "אמר", "ליה", "תני", "מר", "מידי", "במחיצה", "אמר", "ליה", "לא", "והלכתא", "גידוד", "חמשה", "ומחיצה", "חמשה", "מצטרפין"]

abbrev barrier (bank partition : Nat) : Bool := decide (bank + partition ≥ 10)

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 1).take 1 = ["מרימר"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 9).take 4 = ["לרב", "אחא", "בריה", "דרבא"]) else
  false

theorem textualCase (g m : Nat) :
    (inPassage «mareimar» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 0).take 7 = ["דרש", "מרימר", "גידוד", "חמשה", "ומחיצה", "חמשה", "מצטרפין"]) ∧
    (g = 5 → m = 5 → g + m = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «mareimar» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 22).take 6 = ["והלכתא", "גידוד", "חמשה", "ומחיצה", "חמשה", "מצטרפין"]) ∧
    (barrier 5 5 = true ∧ barrier 5 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BankAndPartitionCombine
