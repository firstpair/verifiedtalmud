import VerifiedTalmud.Catalog
/-! 5b:9–10. Only three parasangs away, the size of the camp of Israel. Tanḥum son of Rabbi Ami and Rabbi Mani of Tyre have no catalog entries. His priestly father married a divorcee, which profanes the son; the second flag marks the divorcee. -/
namespace Talmud.StudentRulingAndTheDisqualifiedPriest
open Catalog

def paragraph9 : List String := ["תנחום", "בריה", "דרבי", "אמי", "איקלע", "לחתר", "דרש", "להו", "מותר", "ללתות", "חיטין", "בפסח", "אמרו", "לו", "לאו", "ר'", "מני", "דמן", "צור", "איכא", "הכא", "ותניא", "תלמיד", "אל", "יורה", "הלכה", "במקום", "רבו", "אלא", "אם", "כן", "היה", "רחוק", "ממנו", "שלש", "פרסאות", "כנגד", "מחנה", "ישראל", "אמר", "להו", "לאו", "אדעתאי"]
def paragraph10 : List String := ["רבי", "חייא", "חזייה", "לההוא", "גברא", "דהוה", "קאי", "בבית", "הקברות", "אמר", "ליה", "לאו", "בן", "איש", "פלוני", "כהן", "אתה", "אמר", "ליה", "אין", "אבוה", "דההוא", "גברא", "גבה", "עינים", "הוה", "נתן", "עיניו", "בגרושה", "וחיללו"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayRule (parasangs : Nat) : Bool := decide (3 ≤ parasangs)
abbrev halal (fatherPriest motherDivorcee : Bool) := fatherPriest && motherDivorcee

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 43).take 3 = ["רבי", "חייא", "חזייה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 32).take 4 = ["רחוק", "ממנו", "שלש", "פרסאות"]) ∧
    (mayRule 3 = true ∧ mayRule 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 69).take 4 = ["נתן", "עיניו", "בגרושה", "וחיללו"]) ∧
    (halal true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.StudentRulingAndTheDisqualifiedPriest
