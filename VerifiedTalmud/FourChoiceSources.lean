import VerifiedTalmud.Catalog
/-! 87a:16. Count one for each of rams, lambs, calves and young birds. Moab here is a region. Number the four items from zero. -/
namespace Talmud.FourChoiceSources
open Catalog

def words : List String := ["תנו", "רבנן", "אלים", "ממואב", "כבשים", "מחברון", "עגלים", "משרון", "גוזלות", "מהר", "המלך"]

theorem textualCase (a b c d : Nat) :
    ((words.drop 2).take 9 = ["אלים", "ממואב", "כבשים", "מחברון", "עגלים", "משרון", "גוזלות", "מהר", "המלך"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    ((words.drop 0).take 4 = ["תנו", "רבנן", "אלים", "ממואב"]) ∧
    (k < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourChoiceSources
