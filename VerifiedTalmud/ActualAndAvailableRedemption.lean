import VerifiedTalmud.Catalog
/-! 101b:15–16. Fix the flour as unredeemed. Model the first response before the challenge. Assume the availability in the objection suffices to count as standing for redemption. This isolates the question raised. -/
namespace Talmud.ActualAndAvailableRedemption
open Catalog

def paragraph15 : List String := ["השתא", "מיהא", "לא", "פריק"]
def paragraph16 : List String := ["וכיון", "דאי", "בעי", "פריק", "ליה", "שמעינן", "ליה", "לרבי", "שמעון", "דאמר", "כל", "העומד", "לפדות", "כפדוי", "דמי"]

def words : List String := paragraph15 ++ paragraph16
abbrev treatedAsRedeemed (actual available applyPrinciple : Bool) := actual || (available && applyPrinciple)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["לרבי", "שמעון"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["השתא", "מיהא", "לא", "פריק"] ∧
     (words.drop 4).take 5 = ["וכיון", "דאי", "בעי", "פריק", "ליה"]) ∧
    (treatedAsRedeemed false a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 8 = ["לרבי", "שמעון", "דאמר", "כל", "העומד", "לפדות", "כפדוי", "דמי"]) ∧
    (treatedAsRedeemed r a true ≠ treatedAsRedeemed r a false ↔ r = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

end Talmud.ActualAndAvailableRedemption
