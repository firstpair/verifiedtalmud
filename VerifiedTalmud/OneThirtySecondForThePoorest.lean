import VerifiedTalmud.Catalog
/-! 10b:14–15. One thirty-second; a lamb of 32 units gives a bird of 1. As the Merciful One allowed the poor one thirty-second of the rich offering, the poorest may bring one thirty-second of the poor offering: twice dividing by 32. -/
namespace Talmud.OneThirtySecondForThePoorest
open Catalog

def paragraph14 : List String := ["תנא", "מיולדת", "יליף", "דמתיא", "פרידה", "אחת", "תחת", "כבש", "דהוי", "חד", "מתלתין", "ותרין", "דכבש", "ועד", "כאן", "דלי", "דלות", "כמה", "הוי", "חד", "משית", "עשר", "בדלות", "דמהיכא", "יליף", "מכבש", "ואיל", "עד", "כאן", "פרוטה", "ופלגא", "הוי"]
def paragraph15 : List String := ["אמר", "רבא", "כולה", "מילתא", "מיולדת", "יליף", "וה\"ק", "מדחס", "רחמנא", "עליה", "דדלות", "למיהוי", "חד", "מתלתין", "ותרין", "בעשירות", "ומאי", "היא", "יולדת", "הכי", "חס", "רחמנא", "עליה", "דדלי", "דלות", "למיהוי", "חד", "מן", "תלתין", "ותרין", "בדלות"]

def words : List String := paragraph14 ++ paragraph15
abbrev share (whole parts : Nat) : Nat := whole / parts

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 32).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 8).take 5 = ["דהוי", "חד", "מתלתין", "ותרין", "דכבש"]) ∧
    (share 32 32 = 1 ∧ share 64 32 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 58).take 5 = ["חד", "מן", "תלתין", "ותרין", "בדלות"]) ∧
    (share (share 1024 32) 32 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneThirtySecondForThePoorest
