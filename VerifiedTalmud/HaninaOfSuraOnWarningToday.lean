import VerifiedTalmud.Catalog
/-! 2b:27. Rabbi Yosei son of Rabbi Yehuda holds that the warning is on the husband’s own testimony. The flag marks that he warned. Today there are no bitter waters to test her, so if she secludes herself after the warning she is forbidden to him forever. The flags mark the warning and the seclusion; the waters are absent. -/
namespace Talmud.HaninaOfSuraOnWarningToday
open Catalog

def words : List String := ["א\"ר", "חנינא", "מסורא", "לא", "לימא", "איניש", "לאיתתיה", "בזמן", "הזה", "לא", "תיסתרי", "בהדי", "פלוני", "דילמא", "קי\"ל", "כרבי", "יוסי", "בר'", "יהודה", "דאמר", "קינוי", "על", "פי", "עצמו", "ומיסתתרא", "וליכא", "האידנא", "מי", "סוטה", "למיבדקה", "וקאסר", "לה", "עילויה", "איסורא", "דלעולם"]

abbrev ownWord (p : Person) (warned : Bool) : Bool := decide (p = «rabbi-yose-b-yehudah») && warned
abbrev foreverForbidden (warned secluded waterNow : Bool) : Bool := warned && secluded && !waterNow

def inPassage (p : Person) : Bool :=
  if p = «rav-hanina-from-sura» then decide ((words.drop 0).take 3 = ["א\"ר", "חנינא", "מסורא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 15).take 4 = ["כרבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-hanina-from-sura» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 19).take 5 = ["דאמר", "קינוי", "על", "פי", "עצמו"]) ∧
    (ownWord «rabbi-yose-b-yehudah» w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rav-hanina-from-sura» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 25).take 10 = ["וליכא", "האידנא", "מי", "סוטה", "למיבדקה", "וקאסר", "לה", "עילויה", "איסורא", "דלעולם"]) ∧
    (foreverForbidden w s false = (w && s)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.HaninaOfSuraOnWarningToday
