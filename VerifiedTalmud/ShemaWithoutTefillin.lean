import VerifiedTalmud.Catalog
/-! 14b:24–25. The flags record reciting Shema and wearing tefillin. Only tefillin and Shema are modeled out of the steps Rabbi Yoḥanan lists. -/
namespace Talmud.ShemaWithoutTefillin
open Catalog

def paragraph24 : List String := ["אמר", "עולא", "כל", "הקורא", "ק\"ש", "בלא", "תפילין", "כאילו", "מעיד", "עדות", "שקר", "בעצמו", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "כאילו", "הקריב", "עולה", "בלא", "מנחה", "וזבח", "בלא", "נסכים:"]
def paragraph25 : List String := ["ואמר", "רבי", "יוחנן", "הרוצה", "שיקבל", "עליו", "עול", "מלכות", "שמים", "שלמה"]

def words : List String := paragraph24 ++ paragraph25
abbrev falseWitness (recites tefillin : Bool) := recites && !tefillin
abbrev wholeYoke (tefillin shema : Bool) := tefillin && shema

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 4 = ["אמר", "עולא", "כל", "הקורא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 13).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 4 = ["ואמר", "רבי", "יוחנן", "הרוצה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["כאילו", "מעיד", "עדות", "שקר", "בעצמו"]) ∧
    (falseWitness true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 4 = ["עול", "מלכות", "שמים", "שלמה"]) ∧
    (wholeYoke t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShemaWithoutTefillin
