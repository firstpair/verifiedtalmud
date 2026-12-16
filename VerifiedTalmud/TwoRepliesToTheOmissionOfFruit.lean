import VerifiedTalmud.Catalog
/-! 79b:4. The first reply treats fruit as included in the expression. A separate mention would then be unnecessary even if fruit is common. Where fruit is uncommon the omission is explained regardless of how broadly one reads refreshments. Neither reply by itself proves the proposed rule for fruit. -/
namespace Talmud.TwoRepliesToTheOmissionOfFruit
open Catalog

def words : List String := ["לימא", "מסייע", "ליה", "לפיכך", "אם", "השלים", "במיני", "תרגימא", "יצא", "ואי", "סלקא", "דעתך", "פירי", "בעו", "סוכה", "ליתני", "פירות", "מאי", "מיני", "תרגימא", "פירות", "ואיבעית", "אימא", "באתרא", "דלא", "שכיחי", "פירי"]

abbrev omission121 (included common : Bool) := included || !common

theorem textualCase  :
    ((words.drop 3).take 6 = ["לפיכך", "אם", "השלים", "במיני", "תרגימא", "יצא"] ∧
     (words.drop 15).take 2 = ["ליתני", "פירות"] ∧
     (words.drop 17).take 4 = ["מאי", "מיני", "תרגימא", "פירות"]) ∧
    (omission121 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 21).take 6 = ["ואיבעית", "אימא", "באתרא", "דלא", "שכיחי", "פירי"]) ∧
    (omission121 i false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoRepliesToTheOmissionOfFruit
