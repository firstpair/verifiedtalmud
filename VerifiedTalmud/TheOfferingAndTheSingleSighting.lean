import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 72a:1, 72a:18. For the stated eleventh-day case, keep the consequence for bedding fixed. Contrast Beit Hillel’s exemption with Beit Shammai’s additional liability, modeling just the two outcomes in the dispute. Abaye presents Rav Kahana’s objection to Rav Yosef. Using the later suspension ruling to draw a conclusion about the woman herself requires her to be the very subject of the comparison. The answer instead compares her partner. -/
namespace Talmud.TheOfferingAndTheSingleSighting
open Catalog

def paragraph1 : List String := ["וב\"ה", "אומרים", "פטורים", "מן", "הקרבן"]
def paragraph18 : List String := ["ועוד", "תנן", "הרואה", "ראייה", "אחת", "של", "זוב", "ב\"ש", "אומרים", "כשומרת", "יום", "כנגד", "יום", "ובה\"א", "כבעל", "קרי"]
def context71bp18 : List String := ["מתני׳", "הרואה", "יום", "אחד", "עשר", "וטבלה", "לערב", "ומשמשה"]
def context71bp19 : List String := ["ב\"ש", "אומר", "מטמאין", "משכב", "ומושב", "וחייבין", "בקרבן"]
def context72ap17 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "רב", "כהנא", "הכי", "קא", "קשיא", "ליה", "בשלמא", "היכא", "דראתה", "גזרינן", "ראייה", "דנדה", "אטו", "ראייה", "דזבה", "אלא", "היכא", "דלא", "ראתה", "מאי", "נגזר", "בה"]
def context72bp1 : List String := ["ותניא", "המסיט", "את", "הראייה", "ב\"ש", "אומרים", "תולין", "וב\"ה", "מטהרין"]
def context72bp4 : List String := ["לא", "תימא", "שומרת", "יום", "כנגד", "יום", "אלא", "אימא", "כבועל", "שומרת", "יום", "כנגד", "יום"]
def words : List String := paragraph1 ++ paragraph18

def evaluation (offering : Bool) := (true,offering)
def analogy (sameSubject suspended : Bool) := sameSubject && suspended

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context72ap17.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context72ap17.drop 2).take 2 = ["לרב", "יוסף"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context72ap17.drop 4).take 2 = ["רב", "כהנא"]) else
  false

theorem separate (o : Bool) :
    ((context71bp18.drop 1).take 6 = ["הרואה", "יום", "אחד", "עשר", "וטבלה", "לערב"] ∧
     (context71bp19.drop 2).take 5 = ["מטמאין", "משכב", "ומושב", "וחייבין", "בקרבן"] ∧
     (words.drop 0).take 5 = ["וב\"ה", "אומרים", "פטורים", "מן", "הקרבן"]) ∧
    ((evaluation o).1 = (evaluation false).1 ∧ (evaluation o ≠ evaluation false ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem subject (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     (context72bp1.drop 4).take 5 = ["ב\"ש", "אומרים", "תולין", "וב\"ה", "מטהרין"] ∧
     (context72bp4.drop 6).take 7 = ["אלא", "אימא", "כבועל", "שומרת", "יום", "כנגד", "יום"] ∧
     (words.drop 7).take 11 = ["הרואה", "ראייה", "אחת", "של", "זוב", "ב\"ש", "אומרים", "כשומרת", "יום", "כנגד", "יום"]) ∧
    (analogy true s ≠ analogy false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheOfferingAndTheSingleSighting
