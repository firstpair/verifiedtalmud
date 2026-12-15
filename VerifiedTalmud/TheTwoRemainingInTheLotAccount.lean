import VerifiedTalmud.Catalog
/-! 17a:4. Use the lottery reading and the seventy positions supplied in the surrounding discussion. The count fixes the size of the selected group without determining its members. -/
namespace Talmud.TheTwoRemainingInTheLotAccount
open Catalog

def words : List String := ["ת\"ר", "(במדבר", "יא,", "כו)", "וישארו", "שני", "אנשים", "במחנה", "יש", "אומרים", "בקלפי", "נשתיירו"]

abbrev remain63 (candidates selected : Nat) := candidates - selected

theorem textualCase (n : Nat) :
    ((words.drop 4).take 4 = ["וישארו", "שני", "אנשים", "במחנה"] ∧
     (words.drop 8).take 4 = ["יש", "אומרים", "בקלפי", "נשתיירו"]) ∧
    (remain63 n 70 = 2 ↔ n = 72) := by
  refine ⟨by decide, ?_⟩
  unfold remain63
  omega

theorem consequence (n : Nat) :
    ((words.drop 8).take 4 = ["יש", "אומרים", "בקלפי", "נשתיירו"]) ∧
    (remain63 72 n = 2 ↔ n = 70) := by
  refine ⟨by decide, ?_⟩
  unfold remain63
  omega

end Talmud.TheTwoRemainingInTheLotAccount
