import VerifiedTalmud.Catalog
/-! 65a:6. The flag says whether he was hired for other work. Yes. -/
namespace Talmud.OtherWorkWage
open Catalog

def words : List String := ["שכרו", "לעשות", "עמו", "מלאכה", "אחרת:", "ואע\"ג", "דלא", "א\"ל", "לעיתותי", "ערב"]

abbrev permitted3056 (otherWork : Bool) : Bool := otherWork

theorem textualCase  :
    ((words.drop 0).take 5 = ["שכרו", "לעשות", "עמו", "מלאכה", "אחרת:"]) ∧
    (permitted3056 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["ואע\"ג", "דלא", "א\"ל", "לעיתותי", "ערב"]) ∧
    (permitted3056 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OtherWorkWage
