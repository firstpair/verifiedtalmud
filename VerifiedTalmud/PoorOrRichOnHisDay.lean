import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 111b:6–7. The first flag marks deriving the verbal analogy “hired laborer, hired laborer”, the second a party covered by the first verse. Only with the analogy does the list of the first verse carry over to the second; Rabbi Yosei son of Rabbi Yehuda does not derive it. The baraita reads “for he is poor”: the law applies only to one who can become poor or rich. The first flag marks a hire, the second a hired party who can become poor or rich. -/
namespace Talmud.PoorOrRichOnHisDay
open Catalog

def paragraph6 : List String := ["מ\"ט", "דת\"ק", "דמאחיך", "גמר", "שכיר", "שכיר", "ורבי", "יוסי", "ברבי", "יהודה", "לא", "גמר", "שכיר", "שכיר"]
def paragraph7 : List String := ["נהי", "דלא", "גמר", "שכיר", "שכיר", "בהמה", "וכלים", "משום", "ביומו", "תתן", "שכרו", "נמי", "ניחייב", "תני", "רבי", "חנניא", "אמר", "קרא", "ולא", "תבא", "עליו", "השמש", "כי", "עני", "הוא", "מי", "שהן", "באין", "לידי", "עניות", "ועשירות", "יצאו", "בהמה", "וכלים", "שאינן", "באין", "לידי", "עניות", "ועשירות"]

def words : List String := paragraph6 ++ paragraph7
abbrev carries (analogy fromFirstVerse : Bool) := analogy && fromFirstVerse
abbrev dueByDay (hired poorOrRich : Bool) := hired && poorOrRich

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 6).take 4 = ["ורבי", "יוסי", "ברבי", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hananya-on-poverty-and-wages» then decide ((paragraph7.drop 14).take 2 = ["רבי", "חנניא"]) else
  false

theorem textualCase (c : Bool) :
    (participant «hananya-on-poverty-and-wages» = true) ∧
    ((inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 6).take 8 = ["ורבי", "יוסי", "ברבי", "יהודה", "לא", "גמר", "שכיר", "שכיר"]) ∧
    (carries false c = false ∧ carries true c = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h p : Bool) :
    (participant «hananya-on-poverty-and-wages» = true) ∧
    ((inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 45).take 8 = ["יצאו", "בהמה", "וכלים", "שאינן", "באין", "לידי", "עניות", "ועשירות"]) ∧
    (dueByDay h false = false ∧ dueByDay true p = p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

end Talmud.PoorOrRichOnHisDay
