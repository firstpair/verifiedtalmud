import VerifiedTalmud.Catalog
/-! 75a:3. Split seventy years into elapsed and remaining time. Rav Aḥa bar Yaakov derives the figure from the word for old age. -/
namespace Talmud.DeepSeventyYears
open Catalog

def words : List String := ["ובשעה", "שצמא", "עושה", "תלמים", "תלמים", "בים", "שנאמר", "(איוב", "מא,", "כד)", "אחריו", "יאיר", "נתיב", "אמר", "רב", "אחא", "בר", "יעקב", "אין", "תהום", "חוזר", "לאיתנו", "עד", "שבעים", "שנה", "שנאמר", "(איוב", "מא,", "כד)", "יחשוב", "תהום", "לשיבה", "ואין", "שיבה", "פחותה", "משבעים"]

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 15).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (elapsed remaining : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 18).take 7 = ["אין", "תהום", "חוזר", "לאיתנו", "עד", "שבעים", "שנה"]) ∧
    (elapsed + remaining = 70 → elapsed < 70 → 0 < remaining) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 32).take 4 = ["ואין", "שיבה", "פחותה", "משבעים"]) ∧
    (y < 70 → ¬ 70 ≤ y) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DeepSeventyYears
