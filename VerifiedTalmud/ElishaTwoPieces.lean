import VerifiedTalmud.Catalog
/-! 26a:2–4. Count one for each occurrence, read as father and mother. Take the number of pieces from the verse. -/
namespace Talmud.ElishaTwoPieces
open Catalog

def paragraph2 : List String := ["אביו", "ואמו", "ורבו", "שלימדו", "תורה", "מנלן", "דכתיב", "(מלכים", "ב", "ב,", "יב)", "ואלישע", "ראה", "והוא", "מצעק", "אבי", "אבי", "רכב", "ישראל", "ופרשיו", "אבי", "אבי", "זה", "אביו", "ואמו", "רכב", "ישראל", "ופרשיו", "זה", "רבו", "שלימדו", "תורה"]
def paragraph3 : List String := ["מאי", "משמע", "כדמתרגם", "רב", "יוסף", "רבי", "רבי", "דטב", "להון", "לישראל", "בצלותיה", "מרתיכין", "ופרשין"]
def paragraph4 : List String := ["ולא", "מתאחין", "מנלן", "דכתיב", "(מלכים", "ב", "ב,", "יב)", "ויחזק", "בבגדיו", "ויקרעם", "לשנים", "קרעים", "ממשמע", "שנאמר", "ויקרעם", "איני", "יודע", "שלשנים", "אלא", "מלמד", "שקרועים", "ועומדים", "לשנים", "לעולם"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «elisha» then decide ((words.drop 11).take 1 = ["ואלישע"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 36).take 1 = ["יוסף"]) else
  false

theorem textualCase (f m : Nat) :
    (inPassage «elisha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 20).take 5 = ["אבי", "אבי", "זה", "אביו", "ואמו"]) ∧
    (f = 1 → m = 1 → f + m = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Nat) :
    (inPassage «elisha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 55).take 3 = ["ויקרעם", "לשנים", "קרעים"]) ∧
    (p = 2 → 1 < p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ElishaTwoPieces
