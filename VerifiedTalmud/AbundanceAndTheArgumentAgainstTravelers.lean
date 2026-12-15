import VerifiedTalmud.Catalog
/-! 109a:11–12. Track the bread and gold images from Job repeated in the speech. These are the two textual premises recorded here. Hold abundance fixed. The inhabitants assume that visitors can only diminish their wealth. This models the reasoning criticized by the narrative. -/
namespace Talmud.AbundanceAndTheArgumentAgainstTravelers
open Catalog

def paragraph11 : List String := ["ת\"ר", "אנשי", "סדום", "לא", "נתגאו", "אלא", "בשביל", "טובה", "שהשפיע", "להם", "הקב\"ה", "ומה", "כתיב", "בהם", "(איוב", "כח,", "ה)", "ארץ", "ממנה", "יצא", "לחם", "ותחתיה", "נהפך", "כמו", "אש", "מקום", "ספיר", "אבניה", "ועפרות", "זהב", "לו", "נתיב", "לא", "ידעו", "עיט", "ולא", "שזפתו", "עין", "איה", "לא", "הדריכוהו", "בני", "שחץ", "לא", "עדה", "עליו", "שחל"]
def paragraph12 : List String := ["אמרו", "וכי", "מאחר", "שארץ", "ממנה", "יצא", "לחם", "ועפרות", "זהב", "לו", "למה", "לנו", "עוברי", "דרכים", "שאין", "באים", "אלינו", "אלא", "לחסרינו", "[מממוננו]", "בואו", "ונשכח", "תורת", "רגל", "מארצנו", "שנאמר", "(איוב", "כח,", "ד)", "פרץ", "נחל", "מעם", "גר", "הנשכחים", "מני", "רגל", "דלו", "מאנוש", "נעו"]

def words : List String := paragraph11 ++ paragraph12
abbrev sufficientGoods (bread gold : Bool) := bread && gold
abbrev exclusionArgument (bread gold onlyLoss : Bool) := sufficientGoods bread gold && onlyLoss

def inPassage (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 14).take 1 = ["(איוב"]) else
  false

theorem textualCase (b g : Bool) :
    (inPassage «book-of-job» = true ∧
     (words.drop 17).take 4 = ["ארץ", "ממנה", "יצא", "לחם"] ∧
     (words.drop 25).take 6 = ["מקום", "ספיר", "אבניה", "ועפרות", "זהב", "לו"]) ∧
    (sufficientGoods b g = true ↔ b = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

theorem consequence (l : Bool) :
    (inPassage «book-of-job» = true ∧
     (words.drop 57).take 10 = ["למה", "לנו", "עוברי", "דרכים", "שאין", "באים", "אלינו", "אלא", "לחסרינו", "[מממוננו]"] ∧
     (words.drop 67).take 5 = ["בואו", "ונשכח", "תורת", "רגל", "מארצנו"]) ∧
    (exclusionArgument true true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AbundanceAndTheArgumentAgainstTravelers
