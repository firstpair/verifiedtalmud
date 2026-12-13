import VerifiedTalmud.Catalog
/-! 117a:6. Taking the intervening Hebrew list in order gives ten distinct words even after removal of pointing and punctuation. Drop the common initial preposition from each item. The expression named in the valuation matches exactly the last entry. -/
namespace Talmud.YehoshuaBenLeviAndTheTenExpressionsOfPraise
open Catalog

def words : List String := ["ופליגא", "דידיה", "אדידיה", "דאמר", "ריב\"ל", "בעשרה", "מאמרות", "של", "שבח", "נאמר", "ספר", "תהלים", "בניצוח", "בנגון", "במשכיל", "במזמור", "בשיר", "באשרי", "בתהלה", "בתפלה", "בהודאה", "בהללויה", "גדול", "מכולן", "הללויה", "שכולל", "שם", "ושבח", "בבת", "אחת"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def sequence := (((words.drop 12).take 10).map letters)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 1 = ["ריב\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 4 = ["בעשרה", "מאמרות", "של", "שבח"] ∧
     (words.drop 12).take 2 = ["בניצוח", "בנגון"] ∧
     (words.drop 20).take 2 = ["בהודאה", "בהללויה"]) ∧
    (sequence.length = 10 ∧ sequence.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 22).take 3 = ["גדול", "מכולן", "הללויה"] ∧
     (words.drop 25).take 5 = ["שכולל", "שם", "ושבח", "בבת", "אחת"]) ∧
    (let target := letters (((words.drop 24).take 1).headD ""); ((List.range sequence.length).filter fun i => (sequence[i]?.getD []).tail == target) = [9]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehoshuaBenLeviAndTheTenExpressionsOfPraise
