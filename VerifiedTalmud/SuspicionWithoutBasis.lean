import VerifiedTalmud.Catalog
/-! 18b:18–19. A true flag marks suspicion that arose from hatred, as with the suspicion of Moses in Rav Shmuel bar Yitzḥak’s reading. The flags record being suspected and being guilty. Rav Pappa says he was himself such a case. -/
namespace Talmud.SuspicionWithoutBasis
open Catalog

def paragraph18 : List String := ["תא", "שמע", "(תהלים", "קו,", "טז)", "ויקנאו", "למשה", "במחנה", "לאהרן", "קדוש", "ה'", "רב", "שמואל", "בר", "יצחק", "אמר", "מלמד", "שכל", "אחד", "קינא", "לאשתו", "ממשה", "התם", "משום", "שנאה", "הוא", "דעבוד"]
def paragraph19 : List String := ["ת\"ש", "אמר", "רבי", "יוסי", "יהא", "חלקי", "עם", "מי", "שחושדין", "אותו", "בדבר", "ואין", "בו", "ואמר", "רב", "פפא", "לדידי", "חשדון", "ולא", "הוה", "בי"]

def words : List String := paragraph18 ++ paragraph19
abbrev evidence (hatred : Bool) := !hatred
abbrev praised (suspected guilty : Bool) := suspected && !guilty

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 12).take 3 = ["שמואל", "בר", "יצחק"]) else
  if p = «moses» then decide ((words.drop 6).take 1 = ["למשה"]) else
  if p = «aaron» then decide ((words.drop 8).take 1 = ["לאהרן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 2 = ["רבי", "יוסי"]) else
  if p = «rav-pappa» then decide ((words.drop 41).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 22).take 5 = ["התם", "משום", "שנאה", "הוא", "דעבוד"]) ∧
    (evidence h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s g : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 31).take 9 = ["יהא", "חלקי", "עם", "מי", "שחושדין", "אותו", "בדבר", "ואין", "בו"]) ∧
    (praised s g = true ↔ s = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.SuspicionWithoutBasis
