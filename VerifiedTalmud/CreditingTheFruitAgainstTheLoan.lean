import VerifiedTalmud.Catalog
/-! 112b:2. Follow the translation’s collateral example. Credit the value of fruit against the debt up to the amount owed. Assume the same valuation in both calculations and truncate the balance at zero. -/
namespace Talmud.CreditingTheFruitAgainstTheLoan
open Catalog

def words : List String := ["מצוה", "וגוף", "גדול", "אוכל", "פירות", "ולא", "שכר", "מצוה", "וגוף", "טהור", "נושא", "אשה", "ולו", "בנים"]

abbrev outstanding63 (loan fruit : Nat) := loan - fruit

theorem textualCase (l f : Nat) :
    ((words.drop 0).take 7 = ["מצוה", "וגוף", "גדול", "אוכל", "פירות", "ולא", "שכר"]) ∧
    (f ≤ l → outstanding63 l f + f = l) := by
  refine ⟨by decide, ?_⟩
  unfold outstanding63
  omega

theorem consequence (l f g : Nat) :
    ((words.drop 3).take 4 = ["אוכל", "פירות", "ולא", "שכר"]) ∧
    (outstanding63 (outstanding63 l f) g = outstanding63 l (f+g)) := by
  refine ⟨by decide, ?_⟩
  unfold outstanding63
  omega

end Talmud.CreditingTheFruitAgainstTheLoan
