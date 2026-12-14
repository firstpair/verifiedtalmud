import VerifiedTalmud.Catalog
/-! 68a:6–7. The first flag marks a union forbidden by a prohibition, the second the case of a widow and a High Priest. Rabbi Simai reports that Rabbi Akiva made a mamzer from every prohibited union except a widow married to a High Priest, whose child is only profaned. The flags are as before. Rabbi Yeshevav protests that Akiva ben Yosef rendered a mamzer wherever there is no valid union in Israel; outside the widow case the two reports agree. -/
namespace Talmud.AkivaAndTheMamzerFromProhibitions
open Catalog

def paragraph6 : List String := ["דתניא", "רבי", "סימאי", "אומר", "מן", "הכל", "היה", "ר\"ע", "עושה", "ממזר", "חוץ", "מאלמנה", "לכהן", "גדול", "שהרי", "אמרה", "תורה", "(ויקרא", "כא,", "ו)", "לא", "יחלל", "חילולים", "עושה", "ואין", "עושה", "ממזרות"]
def paragraph7 : List String := ["ולר'", "ישבב", "דאמר", "בואו", "ונצווח", "על", "עקיבא", "בן", "יוסף", "שהיה", "אומר", "כל", "שאין", "לו", "ביאה", "בישראל", "הולד", "ממזר", "הניחא", "לר'", "ישבב", "אי", "לאפוקי", "מדר'", "סימאי", "קאתי", "שפיר"]

def words : List String := paragraph6 ++ paragraph7
abbrev mamzer (prohibitedUnion widowToHighPriest : Bool) : Bool := prohibitedUnion && !widowToHighPriest

def inPassage (p : Person) : Bool :=
  if p = «rebbi-simai» then decide ((words.drop 1).take 3 = ["רבי", "סימאי", "אומר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 32).take 4 = ["על", "עקיבא", "בן", "יוסף"]) else
  if p = «rabbi-yeshevav» then decide ((words.drop 28).take 3 = ["ישבב", "דאמר", "בואו"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-simai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yeshevav» = true ∧
     (words.drop 10).take 4 = ["חוץ", "מאלמנה", "לכהן", "גדול"]) ∧
    (mamzer true true = false ∧ mamzer true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rebbi-simai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yeshevav» = true ∧
     (words.drop 38).take 7 = ["כל", "שאין", "לו", "ביאה", "בישראל", "הולד", "ממזר"]) ∧
    (mamzer p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AkivaAndTheMamzerFromProhibitions
