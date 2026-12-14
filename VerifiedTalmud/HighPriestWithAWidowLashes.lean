import VerifiedTalmud.Catalog
/-! 78a:2–3. He is flogged for “he shall not take” and for “he shall not profane”; the third prohibition, profaning his offspring, applies only when the act was completed, which the flag marks. Each title, widow and divorcee, counts once; the baraita gives two titles and, on Rava’s reading, no more, so the widow alone would bring only one. -/
namespace Talmud.HighPriestWithAWidowLashes
open Catalog

def paragraph2 : List String := ["אמר", "רב", "יהודה", "כהן", "גדול", "באלמנה", "לוקה", "שתים", "אחת", "משום", "(ויקרא", "כא,", "ז)", "לא", "יקח", "ואחת", "משום", "(ויקרא", "כא,", "ו)", "לא", "יחלל", "ולילקי", "נמי", "משום", "(ויקרא", "כא,", "טו)", "לא", "יחלל", "זרעו", "בשלא", "גמר", "ביאתו"]
def paragraph3 : List String := ["מתיב", "רבא", "אלמנה", "וגרושה", "לוקה", "משום", "שני", "שמות", "מאי", "לאו", "שני", "שמות", "ותו", "לא"]

def words : List String := paragraph2 ++ paragraph3
abbrev widowLashes (completedAct : Bool) : Nat := if completedAct then 3 else 2
abbrev names (widow divorcee : Bool) : Nat := (if widow then 1 else 0) + (if divorcee then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יהודה", "כהן"]) else
  if p = «rava» then decide ((words.drop 34).take 3 = ["מתיב", "רבא", "אלמנה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["כהן", "גדול", "באלמנה", "לוקה", "שתים"]) ∧
    (widowLashes false = 2 ∧ widowLashes true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 6 = ["אלמנה", "וגרושה", "לוקה", "משום", "שני", "שמות"]) ∧
    (names true true = 2 ∧ names true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HighPriestWithAWidowLashes
