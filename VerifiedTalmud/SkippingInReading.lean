import VerifiedTalmud.Catalog
/-! 69b:21. Count topics as the baraita does. Number the twelve books in order from one. A skip from book a to a later book b stays inside the collection. -/
namespace Talmud.SkippingInReading
open Catalog

def words : List String := ["והתניא", "מדלגין", "בתורה", "בענין", "אחד", "ובנביא", "בשני", "ענינין", "כאן", "וכאן", "בכדי", "שלא", "יפסיק", "התורגמן", "ואין", "מדלגין", "מנביא", "לנביא", "ובנביא", "של", "שנים", "עשר", "מדלגין"]

theorem textualCase (t p : Nat) :
    ((words.drop 1).take 7 = ["מדלגין", "בתורה", "בענין", "אחד", "ובנביא", "בשני", "ענינין"]) ∧
    (t = 1 → p = 2 → p - t = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    ((words.drop 18).take 5 = ["ובנביא", "של", "שנים", "עשר", "מדלגין"]) ∧
    (1 ≤ a → a < b → b ≤ 12 → a < 12 ∧ b - a ≤ 11) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SkippingInReading
