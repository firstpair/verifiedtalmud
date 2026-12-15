import VerifiedTalmud.Catalog
/-! 77b:17. Assume payment remains outstanding under the circumstances of this statement. Pursuit refers to repeated demands. Only the two patterns contrasted here are in scope. The model makes no claim about a single request. -/
namespace Talmud.TheSellerWhoKeepsAskingForPayment
open Catalog

def words : List String := ["דאמר", "רבא", "האי", "מאן", "דזבין", "מידי", "לחבריה", "וקא", "עייל", "ונפיק", "אזוזי", "לא", "קני", "לא", "קא", "עייל", "ונפיק", "אזוזי", "קני"]

inductive Conduct where | pursues | waits deriving DecidableEq
abbrev acquired (c : Conduct) := c = .waits

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (c : Conduct) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["וקא", "עייל", "ונפיק", "אזוזי", "לא", "קני"] ∧
     (words.drop 13).take 6 = ["לא", "קא", "עייל", "ונפיק", "אזוזי", "קני"]) ∧
    (¬ acquired c ↔ c = .pursues) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x y : Conduct) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["לא", "קא", "עייל", "ונפיק", "אזוזי", "קני"]) ∧
    ((acquired x ↔ acquired y) ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.TheSellerWhoKeepsAskingForPayment
