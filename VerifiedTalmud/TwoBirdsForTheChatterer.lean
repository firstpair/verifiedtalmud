import VerifiedTalmud.Catalog
/-! 16b:3–5. He brings two birds, one pair, because he sinned by chattering speech. The definition counts two birds per pair. The first flag marks seeing an unseemly act and the second that the first rebuke was accepted. The doubled verb teaches that one rebukes again when it was not accepted. -/
namespace Talmud.TwoBirdsForTheChatterer
open Catalog

def paragraph3 : List String := ["אמר", "רבי", "יהודה", "בן", "לוי", "מה", "נשתנה", "מצורע", "שאמרה", "תורה", "יביא", "{ויקרא", "י״ד:ד׳", "}", "שתי", "ציפרים", "לטהרתו", "אמר", "הקב\"ה", "הוא", "עושה", "מעשה", "פטיט", "לפיכך", "אמרה", "תורה", "יביא", "קרבן", "פטיט"]
def paragraph4 : List String := ["תנו", "רבנן", "(ויקרא", "יט,", "יז)", "לא", "תשנא", "את", "אחיך", "בלבבך", "יכול", "לא", "יכנו", "לא", "יסטרנו", "ולא", "יקלקלנו", "ת\"ל", "בלבבך", "שנאה", "שבלב", "הכתוב", "מדבר"]
def paragraph5 : List String := ["מנין", "לרואה", "בחבירו", "דבר", "מגונה", "שחייב", "להוכיחו", "שנאמר", "(ויקרא", "יט,", "יז)", "הוכח", "תוכיח", "הוכיחו", "ולא", "קבל", "מנין", "שיחזור", "ויוכיחנו", "תלמוד", "לומר", "תוכיח", "מכל", "מקום", "יכול", "אפי'", "משתנים", "פניו", "ת\"ל", "לא", "תשא", "עליו", "חטא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev birds (pair_ : Nat) : Nat := 2 * pair_
abbrev rebukeAgain (sawUnseemly accepted : Bool) := sawUnseemly && !accepted

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jehudah-b-levi» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "יהודה", "בן", "לוי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rebbi-jehudah-b-levi» = true ∧
     (words.drop 14).take 3 = ["שתי", "ציפרים", "לטהרתו"]) ∧
    (birds 1 = 2 ∧ birds n = n + n) := by
  refine ⟨by decide, ?_⟩
  unfold birds
  omega

theorem consequence (s a : Bool) :
    (inPassage «rebbi-jehudah-b-levi» = true ∧
     (words.drop 65).take 6 = ["הוכיחו", "ולא", "קבל", "מנין", "שיחזור", "ויוכיחנו"]) ∧
    (rebukeAgain s a = true ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.TwoBirdsForTheChatterer
