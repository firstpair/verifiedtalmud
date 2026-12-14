import VerifiedTalmud.Catalog
/-! 11a:9–10. Count the stones and the beams as one each. Count the house, the two angels of the school of Rabbi Sheila, the soul of Rabbi Ḥidka and the limbs as one answer each. -/
namespace Talmud.WhoTestifiesAgainstAPerson
open Catalog

def paragraph9 : List String := ["ושמא", "יאמר", "אדם", "מי", "מעיד", "בי", "אבני", "ביתו", "של", "אדם", "וקורות", "ביתו", "של", "אדם", "מעידים", "בו", "שנאמר", "(חבקוק", "ב,", "יא)", "כי", "אבן", "מקיר", "תזעק", "וכפיס", "מעץ", "יעננה", "דבי", "רבי", "שילא", "אמרי", "שני", "מלאכי", "השרת", "המלוין", "לו", "לאדם", "הן", "מעידין", "עליו", "שנאמר", "(תהלים", "צא,", "יא)", "כי", "מלאכיו", "יצוה", "לך"]
def paragraph10 : List String := ["רבי", "חידקא", "אומר", "נשמתו", "של", "אדם", "היא", "מעידה", "עליו", "שנאמר", "(מיכה", "ז,", "ה)", "משוכבת", "חיקך", "שמור", "פתחי", "פיך", "ויש", "אומרים", "אבריו", "של", "אדם", "מעידים", "בו", "שנאמר", "(ישעיהו", "מג,", "י)", "אתם", "עדי", "נאם", "ה'"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rabbi-sheila» then decide ((words.drop 27).take 4 = ["דבי", "רבי", "שילא", "אמרי"]) else
  if p = «rabbi-hidqa» then decide ((words.drop 48).take 3 = ["רבי", "חידקא", "אומר"]) else
  false

theorem textualCase (s b : Nat) :
    (inPassage «rabbi-sheila» = true ∧
     inPassage «rabbi-hidqa» = true ∧
     (words.drop 6).take 10 = ["אבני", "ביתו", "של", "אדם", "וקורות", "ביתו", "של", "אדם", "מעידים", "בו"]) ∧
    (s = 1 → b = 1 → s + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h a s l : Nat) :
    (inPassage «rabbi-sheila» = true ∧
     inPassage «rabbi-hidqa» = true ∧
     (words.drop 66).take 7 = ["ויש", "אומרים", "אבריו", "של", "אדם", "מעידים", "בו"]) ∧
    (h = 1 → a = 1 → s = 1 → l = 1 → h + a + s + l = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WhoTestifiesAgainstAPerson
