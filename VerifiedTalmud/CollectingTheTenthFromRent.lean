import VerifiedTalmud.Catalog
/-! 67a:1. Rav Ashi recalls collecting even from house rentals in Rav Kahana’s school. Use integer units to compare the tenth before and after a multiple of ten is added. The remainder records any fractional part in tenths of the chosen unit. The arithmetic imposes no rounding rule on the text. -/
namespace Talmud.CollectingTheTenthFromRent
open Catalog

def words : List String := ["אגבה", "עישור", "נכסי", "אפי'", "מאצטרובלי", "דריחיים", "א\"ר", "אשי", "כי", "הוינן", "בי", "רב", "כהנא", "מגבינן", "אפי'", "מעמלא", "דבתי:"]

abbrev tenth113 (base rent : Nat) := (base + rent) / 10

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 1 = ["אשי"]) else
  false

theorem textualCase (b r : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 1).take 2 = ["עישור", "נכסי"] ∧
     (words.drop 6).take 2 = ["א\"ר", "אשי"] ∧
     (words.drop 15).take 2 = ["מעמלא", "דבתי:"]) ∧
    (tenth113 b (r + 10) = tenth113 b r + 1) := by
  refine ⟨by decide, ?_⟩
  unfold tenth113
  omega

theorem consequence (b r : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 1).take 2 = ["עישור", "נכסי"] ∧
     (words.drop 13).take 4 = ["מגבינן", "אפי'", "מעמלא", "דבתי:"]) ∧
    (10 * tenth113 b r = b + r ↔ (b + r) % 10 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold tenth113
  omega

end Talmud.CollectingTheTenthFromRent
