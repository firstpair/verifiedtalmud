import VerifiedTalmud.Catalog
/-! 88b:2. Sky-blue wool. Three colors twisted. -/
namespace Talmud.RobeAllOfBlue
open Catalog

def words : List String := ["ת\"ר", "מעיל", "כולו", "של", "תכלת", "היה", "שנאמר", "(שמות", "לט,", "כב)", "ויעש", "את", "מעיל", "האפוד", "כליל", "תכלת", "שוליו", "כיצד", "מביא", "תכלת", "וארגמן", "ותולעת", "שני", "שזורין", "ועושה", "אותן", "כמין", "רימונים", "שלא", "פיתחו", "פיהן", "וכמין", "קונאות", "של", "קנסות", "שבראשי", "תינוקות"]

abbrev colors2650 : List String := ["sky-blue","purple","scarlet"]

theorem textualCase  :
    ((words.drop 1).take 5 = ["מעיל", "כולו", "של", "תכלת", "היה"]) ∧
    (colors2650.head? = some "sky-blue") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["מביא", "תכלת", "וארגמן", "ותולעת", "שני", "שזורין"]) ∧
    (colors2650.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RobeAllOfBlue
