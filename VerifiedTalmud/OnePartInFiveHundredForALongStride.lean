import VerifiedTalmud.Catalog
/-! 10b:10. Represent the original quantity by five hundred equal parts. This computes the reported fraction without making a physiological claim. The arithmetic covers one step only. No rule for compounding successive losses is assumed. -/
namespace Talmud.OnePartInFiveHundredForALongStride
open Catalog

def words : List String := ["במתניתא", "תנא", "אל", "תפסיעו", "פסיעה", "גסה", "והכניסו", "חמה", "לעיר", "אל", "תפסיעו", "פסיעה", "גסה", "דאמר", "מר", "פסיעה", "גסה", "נוטלת", "אחד", "מחמש", "מאות", "ממאור", "עיניו", "של", "אדם"]

abbrev afterStride67 (unit : Nat) := 500 * unit - unit

theorem textualCase (u : Nat) :
    ((words.drop 15).take 10 = ["פסיעה", "גסה", "נוטלת", "אחד", "מחמש", "מאות", "ממאור", "עיניו", "של", "אדם"]) ∧
    (afterStride67 u = 499 * u) := by
  refine ⟨by decide, ?_⟩
  unfold afterStride67
  omega

theorem consequence (u : Nat) :
    ((words.drop 2).take 4 = ["אל", "תפסיעו", "פסיעה", "גסה"] ∧
     (words.drop 17).take 4 = ["נוטלת", "אחד", "מחמש", "מאות"]) ∧
    (afterStride67 u < 500 * u ↔ 0 < u) := by
  refine ⟨by decide, ?_⟩
  unfold afterStride67
  omega

end Talmud.OnePartInFiveHundredForALongStride
