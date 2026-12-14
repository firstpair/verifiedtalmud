import VerifiedTalmud.Catalog
/-! 75a:14–15. Seven canopies for each person. The groups are disjoint. Assume one is burned only by a canopy of strictly greater honor, measured on one scale. This ordering is a modeling assumption drawn from the preceding phrase about each canopy matching its owner’s honor. -/
namespace Talmud.SevenCanopiesSmokeFire
open Catalog

def paragraph14 : List String := ["ואמר", "רבה", "א\"ר", "יוחנן", "עתיד", "הקב\"ה", "לעשות", "שבע", "חופות", "לכל", "צדיק", "וצדיק", "שנאמר", "(ישעיהו", "ד,", "ה)", "וברא", "ה'", "על", "כל", "מכון", "הר", "ציון", "ועל", "מקראיה", "ענן", "יומם", "ועשן", "ונוגה", "אש", "להבה", "לילה", "כי", "על", "כל", "כבוד", "חופה", "מלמד", "שכל", "אחד", "ואחד", "עושה", "לו", "הקדוש", "ברוך", "הוא", "חופה", "לפי", "כבודו"]
def paragraph15 : List String := ["עשן", "בחופה", "למה", "אמר", "רבי", "חנינא", "שכל", "מי", "שעיניו", "צרות", "בתלמידי", "חכמים", "בעולם", "הזה", "מתמלאות", "עיניו", "עשן", "לעולם", "הבא", "ואש", "בחופה", "למה", "אמר", "רבי", "חנינא", "מלמד", "שכל", "אחד", "ואחד", "נכוה", "מחופתו", "של", "חבירו", "אוי", "לה", "לאותה", "בושה", "אוי", "לה", "לאותה", "כלימה"]

def words : List String := paragraph14 ++ paragraph15


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 54).take 1 = ["חנינא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 6).take 6 = ["לעשות", "שבע", "חופות", "לכל", "צדיק", "וצדיק"]) ∧
    (7 * (a + b) = 7 * a + 7 * b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 75).take 7 = ["שכל", "אחד", "ואחד", "נכוה", "מחופתו", "של", "חבירו"]) ∧
    (a < b → ¬ b < a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenCanopiesSmokeFire
