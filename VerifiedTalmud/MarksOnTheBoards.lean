import VerifiedTalmud.Catalog
/-! 103b:2–3. One scratch across two boards, or two scratches on one board, each give two marks, as on the boards of the Tabernacle. Not only for the whole name, garment or sieve, and not for a single letter, thread or mesh. The second flag says the part is of a kind that endures. -/
namespace Talmud.MarksOnTheBoards
open Catalog

def paragraph2 : List String := ["א\"ר", "יוסי", "וכי", "משום", "כותב", "הוא", "חייב", "והלא", "אינו", "חייב", "אלא", "משום", "רושם", "שכן", "רושמין", "על", "קרשי", "המשכן", "לידע", "איזו", "היא", "בן", "זוגו", "לפיכך", "שרט", "שריטה", "אחת", "על", "שני", "נסרין", "או", "שתי", "שריטות", "על", "נסר", "אחד", "חייב"]
def paragraph3 : List String := ["רבי", "שמעון", "אומר", "(ויקרא", "ד,", "כב)", "ועשה", "אחת", "יכול", "עד", "שיכתוב", "את", "כל", "השם", "עד", "שיארוג", "כל", "הבגד", "עד", "שיעשה", "את", "כל", "הנפה", "ת\"ל", "מאחת", "אי", "מאחת", "יכול", "אפילו", "לא", "כתב", "אלא", "אות", "אחת", "ואפילו", "לא", "ארג", "אלא", "חוט", "אחד", "ואפילו", "לא", "עשה", "אלא", "בית", "אחד", "בנפה", "ת\"ל", "אחת", "הא", "כיצד", "אינו", "חייב", "עד", "שיעשה", "מלאכה", "שכיוצא", "בה", "מתקיימת"]

def words : List String := paragraph2 ++ paragraph3
abbrev marks (scratches boards : Nat) : Nat := scratches * boards
abbrev liable (wholeWork enduringPart : Bool) := wholeWork || enduringPart

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 4 = ["יוסי", "וכי", "משום", "כותב"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 37).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 13 = ["שרט", "שריטה", "אחת", "על", "שני", "נסרין", "או", "שתי", "שריטות", "על", "נסר", "אחד", "חייב"]) ∧
    (marks 1 2 = 2 ∧ marks 2 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 88).take 8 = ["אינו", "חייב", "עד", "שיעשה", "מלאכה", "שכיוצא", "בה", "מתקיימת"]) ∧
    (liable false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MarksOnTheBoards
