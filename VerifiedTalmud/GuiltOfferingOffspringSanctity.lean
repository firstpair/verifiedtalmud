import VerifiedTalmud.Catalog
/-! 19b:3–4. Kind 1 is a burnt offering, kind 2 a guilt offering. The offspring of a female designated as a guilt offering lacks the sanctity of a burnt offering. One might think that where the fetus shares the mother’s guilt-offering sanctity it is offered; the ruling excludes that too. -/
namespace Talmud.GuiltOfferingOffspringSanctity
open Catalog

def paragraph3 : List String := ["אי", "הכי", "אדמשמע", "לן", "דאין", "בנה", "קרב", "אשם", "נישמעינן", "דאין", "בנה", "קרב", "עולה", "והוא", "הדין", "לאשם"]
def paragraph4 : List String := ["אי", "אשמעינן", "עולה", "הוה", "אמינא", "עולה", "הוא", "דלא", "קרבה", "דלא", "אקדשה", "לאמה", "קדושה", "עוברה", "אבל", "אשם", "אימא", "ולד", "קרב", "אשם", "קמ\"ל"]

def words : List String := paragraph3 ++ paragraph4
abbrev sameSanctity (fetusKind motherKind : Nat) : Bool := fetusKind == motherKind

theorem textualCase  :
    ((words.drop 8).take 5 = ["נישמעינן", "דאין", "בנה", "קרב", "עולה"]) ∧
    (sameSanctity 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 6 = ["אבל", "אשם", "אימא", "ולד", "קרב", "אשם"]) ∧
    (sameSanctity 2 2 = true ∧ sameSanctity 1 2 ≠ sameSanctity 2 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuiltOfferingOffspringSanctity
