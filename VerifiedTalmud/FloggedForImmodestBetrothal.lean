import VerifiedTalmud.Catalog
/-! 52a:4–6. The first flag says the yavam had intercourse, the second that he performed levirate betrothal. Intercourse acquires the yevama even without levirate betrothal; levirate betrothal alone does not complete the acquisition. The mitzva is to betroth first, which the model leaves aside. One who betroths by intercourse, one who betroths in the marketplace, and one who betroths without a prior match. These are rabbinic lashes for rebelliousness; the betrothal itself stands. -/
namespace Talmud.FloggedForImmodestBetrothal
open Catalog

def paragraph4 : List String := ["גופא", "אמר", "רב", "הונא", "מצות", "יבמין", "מקדש", "ואחר", "כך", "בועל", "ואם", "בעל", "ועשה", "מאמר", "קנה", "אם", "בעל", "ועשה", "מאמר", "פשיטא", "דהא", "קניה", "בביאה", "אלא", "אימא", "אם", "בעל", "בלא", "מאמר", "קנה"]
def paragraph5 : List String := ["והתניא", "לוקה", "מכת", "מרדות", "מדרבנן"]
def paragraph6 : List String := ["דרב", "מנגיד", "מאן", "דמקדש", "בביאה", "ומאן", "דמקדש", "בשוקא", "ומאן", "דמקדש", "בלא", "שדוכי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev acquiresYevama (intercourse betrothal : Bool) : Bool := intercourse
abbrev flogged (byIntercourse inMarket noMatch : Bool) : Bool := byIntercourse || inMarket || noMatch

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["גופא", "אמר", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 35).take 2 = ["דרב", "מנגיד"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 7 = ["אלא", "אימא", "אם", "בעל", "בלא", "מאמר", "קנה"]) ∧
    (acquiresYevama true b = true ∧ acquiresYevama false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 35).take 12 = ["דרב", "מנגיד", "מאן", "דמקדש", "בביאה", "ומאן", "דמקדש", "בשוקא", "ומאן", "דמקדש", "בלא", "שדוכי"]) ∧
    (flogged true m s = true ∧ flogged false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.FloggedForImmodestBetrothal
