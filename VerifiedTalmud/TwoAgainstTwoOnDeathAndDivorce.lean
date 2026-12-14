import VerifiedTalmud.Catalog
/-! 22b:4–5. Only in the divorce case; in the death case she remains. The flags mark the divorce case and remarriage. A single witness the Torah believes counts as two; the other single witness counts as one. -/
namespace Talmud.TwoAgainstTwoOnDeathAndDivorce
open Catalog

def paragraph4 : List String := ["אמר", "רבי", "יוחנן", "שנים", "אומרים", "מת", "ושנים", "אומרים", "לא", "מת", "הרי", "זו", "לא", "תנשא", "ואם", "נשאת", "לא", "תצא", "שנים", "אומרים", "נתגרשה", "ושנים", "אומרים", "לא", "נתגרשה", "הרי", "זו", "לא", "תנשא", "ואם", "נשאת", "תצא"]
def paragraph5 : List String := ["מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "אמר", "אביי", "תרגמה", "בעד", "אחד", "עד", "אחד", "אומר", "מת", "הימנוהו", "רבנן", "כבי", "תרי", "וכדעולא", "דאמר", "עולא", "כל", "מקום", "שהאמינה", "תורה", "עד", "אחד", "הרי", "כאן", "שנים", "והאי", "דקאמר", "לא", "מת", "הוה", "ליה", "חד", "ואין", "דבריו", "של", "אחד", "במקום", "שנים"]

def words : List String := paragraph4 ++ paragraph5
abbrev mustLeave (divorceCase remarried : Bool) := divorceCase && remarried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «abaye» then decide ((words.drop 38).take 2 = ["אמר", "אביי"]) else
  if p = «ulla» then decide ((words.drop 52).take 2 = ["דאמר", "עולא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 14).take 7 = ["ואם", "נשאת", "לא", "תצא", "שנים", "אומרים", "נתגרשה"]) ∧
    (mustLeave false r = false ∧ mustLeave true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (believed other : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 54).take 9 = ["כל", "מקום", "שהאמינה", "תורה", "עד", "אחד", "הרי", "כאן", "שנים"]) ∧
    (believed = 2 → other = 1 → other < believed) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoAgainstTwoOnDeathAndDivorce
