import VerifiedTalmud.Catalog
/-! 94b:4–5. For Rabbi Akiva the wife would be the sister of his divorcee, needing a get, hence forbidden to him. ר"ע is Rabbi Akiva. The first Tanna: only a married woman who remarried by court ruling (one). Rabbi Akiva adds a brother’s wife and a wife’s sister: three. -/
namespace Talmud.ArayotThatNeedADivorce
open Catalog

def paragraph4 : List String := ["אמרינן", "מתוך", "שנאסרה", "אשת", "גיסו", "אגיסו", "תיאסר", "אשתו", "עליו", "לימא", "מתניתין", "דלא", "כר\"ע", "דאי", "ר\"ע", "הויא", "לה", "אחות", "גרושתו"]
def paragraph5 : List String := ["דתניא", "כל", "עריות", "שבתורה", "אין", "צריכות", "הימנו", "גט", "חוץ", "מאשת", "איש", "שנשאת", "על", "פי", "ב\"ד", "ור\"ע", "מוסיף", "אף", "אשת", "אח", "ואחות", "אשה", "וכיון", "דאמר", "ר\"ע", "בעיא", "גט", "ממילא", "איתסרא", "עליה", "דהויא", "לה", "אחות", "גרושתו"]

def words : List String := paragraph4 ++ paragraph5
abbrev needGet (akiva : Bool) : Nat := if akiva then 3 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 34).take 2 = ["ור\"ע", "מוסיף"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 10 = ["לימא", "מתניתין", "דלא", "כר\"ע", "דאי", "ר\"ע", "הויא", "לה", "אחות", "גרושתו"]) ∧
    (needGet true = 3 ∧ needGet false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 14 = ["חוץ", "מאשת", "איש", "שנשאת", "על", "פי", "ב\"ד", "ור\"ע", "מוסיף", "אף", "אשת", "אח", "ואחות", "אשה"]) ∧
    (a = 2 → needGet false + a = needGet true) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

end Talmud.ArayotThatNeedADivorce
