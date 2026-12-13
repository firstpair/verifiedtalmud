import VerifiedTalmud.Catalog
/-! 13a:5. At the stated sixteen-day figure the two views differ at Sukkot alone. Rabbi Shimon’s “also” retains the Passover ruling. Among the two named views, identical answers at the two festivals identify Rabbi Shimon uniquely. No other day count is inferred. -/
namespace Talmud.SixteenDaysAtTwoFestivals
open Catalog

def words : List String := ["ר'", "יוסי", "אומר", "מחשבין", "ששה", "עשר", "לפני", "הפסח", "מעברין", "ששה", "עשר", "לפני", "החג", "אין", "מעברין", "ר\"ש", "אומר", "אף", "ששה", "עשר", "לפני", "החג", "מעברין", "אחרים", "אומרים", "מיעוטו", "וכמה", "מיעוטו", "ארבעה", "עשר", "יום", "קשיא"]

def ruling (shimon autumn : Bool) := shimon || !autumn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 1 = ["יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 11 = ["ששה", "עשר", "לפני", "הפסח", "מעברין", "ששה", "עשר", "לפני", "החג", "אין", "מעברין"] ∧
     (words.drop 17).take 6 = ["אף", "ששה", "עשר", "לפני", "החג", "מעברין"]) ∧
    (ruling true a ≠ ruling false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 8 = ["ר\"ש", "אומר", "אף", "ששה", "עשר", "לפני", "החג", "מעברין"]) ∧
    (ruling s false = ruling s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SixteenDaysAtTwoFestivals
