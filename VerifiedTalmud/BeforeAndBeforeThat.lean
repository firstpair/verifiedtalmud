import VerifiedTalmud.Catalog
/-! 118b:14–16. Count the preceding terms the verse reaches. Reaching the second term back includes the handle. -/
namespace Talmud.BeforeAndBeforeThat
open Catalog

def paragraph14 : List String := ["במאי", "קמיפלגי", "איבעית", "אימא", "סברא", "איבעית", "אימא", "קרא"]
def paragraph15 : List String := ["איבעית", "אימא", "קרא", "מר", "סבר", "מקרא", "נדרש", "לפניו", "ולא", "לפני", "פניו"]
def paragraph16 : List String := ["ומר", "סבר", "מקרא", "נדרש", "לפניו", "ולפני", "פניו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev reach2221 (rav : Bool) : Nat := if rav then 1 else 2
abbrev handleImports2221 (rav : Bool) : Bool := decide (2 ≤ reach2221 rav)

theorem textualCase  :
    ((words.drop 11).take 8 = ["מר", "סבר", "מקרא", "נדרש", "לפניו", "ולא", "לפני", "פניו"]) ∧
    (reach2221 true = 1 ∧ reach2221 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 7 = ["ומר", "סבר", "מקרא", "נדרש", "לפניו", "ולפני", "פניו"]) ∧
    (handleImports2221 false = true ∧ handleImports2221 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeforeAndBeforeThat
