import VerifiedTalmud.Catalog
/-! 24a:10. A true flag marks a woman. The teaching excludes a man. The flags record exposure in front and behind. Rav Huna’s rule ignores the second. -/
namespace Talmud.HunaSeatedRecitation
open Catalog

def words : List String := ["אמר", "מר", "זה", "מחזיר", "פניו", "וקורא", "ק\"ש", "והא", "איכא", "עגבות", "מסייע", "ליה", "לרב", "הונא", "דא\"ר", "הונא", "עגבות", "אין", "בהם", "משום", "ערוה", "לימא", "מסייע", "ליה", "לרב", "הונא", "האשה", "יושבת", "וקוצה", "לה", "חלתה", "ערומה", "מפני", "שיכולה", "לכסות", "פניה", "בקרקע", "אבל", "לא", "האיש"]

abbrev mayBless (woman : Bool) := woman
abbrev hunaExposure (front _back : Bool) := front

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 12).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 26).take 6 = ["האשה", "יושבת", "וקוצה", "לה", "חלתה", "ערומה"]) ∧
    (mayBless w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 16).take 5 = ["עגבות", "אין", "בהם", "משום", "ערוה"]) ∧
    (hunaExposure f b = hunaExposure f (!b)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.HunaSeatedRecitation
