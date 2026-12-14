import VerifiedTalmud.Catalog
/-! 97b:7–8. The first flag says the coin is of Jerusalem, the second that Israel’s hand is strong over the nations. Rabbi Zeira reconciles the two baraitot by the time each speaks of. Coin 1 is that of Jerusalem, bearing David and Solomon; coin 2 is that of Abraham our father, bearing an old man and woman and a young man and maiden. -/
namespace Talmud.CoinsOfJerusalemAndOfAbraham
open Catalog

def paragraph7 : List String := ["והתניא", "התקינו", "שיהו", "המעות", "יוצאות", "בירושלים", "מפני", "כך", "א\"ר", "זירא", "לא", "קשיא", "כאן", "בזמן", "שיד", "ישראל", "תקיפה", "על", "אומות", "העולם", "כאן", "בזמן", "שיד", "אומות", "העולם", "תקיפה", "על", "עצמן"]
def paragraph8 : List String := ["ת\"ר", "איזהו", "מטבע", "של", "ירושלים", "דוד", "ושלמה", "מצד", "אחד", "וירושלים", "עיר", "הקודש", "מצד", "אחר", "ואיזהו", "מטבע", "של", "אברהם", "אבינו", "זקן", "וזקינה", "מצד", "אחד", "ובחור", "ובתולה", "מצד", "אחר"]

def words : List String := paragraph7 ++ paragraph8
abbrev circulatesAbroad (fromJerusalem israelStrong : Bool) : Bool := !fromJerusalem || israelStrong
def coinOf (p : Person) : Nat := if p = «king-david» then 1 else if p = «king-solomon» then 1 else if p = «abraham» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 9).take 3 = ["זירא", "לא", "קשיא"]) else
  if p = «king-david» then decide ((words.drop 33).take 3 = ["דוד", "ושלמה", "מצד"]) else
  if p = «king-solomon» then decide ((words.drop 34).take 3 = ["ושלמה", "מצד", "אחד"]) else
  if p = «abraham» then decide ((words.drop 44).take 3 = ["של", "אברהם", "אבינו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 12).take 8 = ["כאן", "בזמן", "שיד", "ישראל", "תקיפה", "על", "אומות", "העולם"]) ∧
    (circulatesAbroad true true = true ∧ circulatesAbroad true false = false ∧ circulatesAbroad false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 33).take 4 = ["דוד", "ושלמה", "מצד", "אחד"]) ∧
    (coinOf «king-david» = coinOf «king-solomon» ∧ coinOf «abraham» = 2 ∧ coinOf «abraham» ≠ coinOf «king-david») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoinsOfJerusalemAndOfAbraham
