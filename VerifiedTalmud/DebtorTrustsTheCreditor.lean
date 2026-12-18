import VerifiedTalmud.Catalog
/-! 35a:7. The flag says whether the party trusted is the creditor. He does not trust the debtor. -/
namespace Talmud.DebtorTrustsTheCreditor
open Catalog

def words : List String := ["ומאי", "שנא", "לוה", "דמהימן", "ליה", "למלוה", "ומאי", "שנא", "מלוה", "דלא", "מהימן", "ליה", "ללוה", "לוה", "מקיים", "ביה", "במלוה", "(משלי", "יא,", "ג)", "תומת", "ישרים", "תנחם", "מלוה", "מקיים", "ביה", "בלוה", "(משלי", "יא,", "ג)", "וסלף", "בוגדים", "ישדם:"]

abbrev trusted2618 (creditor : Bool) : Bool := creditor

theorem textualCase  :
    ((words.drop 0).take 6 = ["ומאי", "שנא", "לוה", "דמהימן", "ליה", "למלוה"]) ∧
    (trusted2618 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 10 = ["מלוה", "מקיים", "ביה", "בלוה", "(משלי", "יא,", "ג)", "וסלף", "בוגדים", "ישדם:"]) ∧
    (trusted2618 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DebtorTrustsTheCreditor
