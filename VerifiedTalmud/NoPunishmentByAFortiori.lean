import VerifiedTalmud.Catalog
/-! 5b:15–16. By “wicked”. By “murderer”. -/
namespace Talmud.NoPunishmentByAFortiori
open Catalog

def paragraph15 : List String := ["חייבי", "מלקיות", "מנין", "תלמוד", "לומר", "רשע", "רשע"]
def paragraph16 : List String := ["חייבי", "גליות", "מנין", "אתיא", "רוצח", "רוצח"]

def words : List String := paragraph15 ++ paragraph16
abbrev analogies2636 : List String := ["wicked","murderer"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["חייבי", "מלקיות", "מנין", "תלמוד", "לומר", "רשע", "רשע"]) ∧
    (analogies2636.head? = some "wicked") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["חייבי", "גליות", "מנין", "אתיא", "רוצח", "רוצח"]) ∧
    (analogies2636.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoPunishmentByAFortiori
