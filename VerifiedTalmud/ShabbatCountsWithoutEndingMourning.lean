import VerifiedTalmud.Catalog
/-! 23a:10. Counting one day reduces the balance by one without canceling the remainder. The local practices concerning private rites diverge on 23b. The balance follows from the count irrespective of which practice is followed. -/
namespace Talmud.ShabbatCountsWithoutEndingMourning
open Catalog

def words : List String := ["מפני", "שאמרו", "שבת", "עולה", "ואינה", "מפסקת:", "בני", "יהודה", "ובני", "גלילא", "הני", "אמרי"]

abbrev remaining738 (prior : Nat) := 7 - (prior + 1)

theorem textualCase (n : Nat) :
    ((words.drop 2).take 4 = ["שבת", "עולה", "ואינה", "מפסקת:"]) ∧
    (n < 7 → remaining738 n + 1 = 7 - n) := by
  refine ⟨by decide, ?_⟩
  unfold remaining738
  omega

theorem consequence (n : Nat) :
    ((words.drop 6).take 6 = ["בני", "יהודה", "ובני", "גלילא", "הני", "אמרי"]) ∧
    (0 < remaining738 n ↔ n < 6) := by
  refine ⟨by decide, ?_⟩
  unfold remaining738
  omega

end Talmud.ShabbatCountsWithoutEndingMourning
