import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 94b:7–10. Represent the two named targets separately. Only the ten tribes fall within the stated prophetic scope. Model the stated ground for protection under oppression without inferring the fate of others. -/
namespace Talmud.TenTribesAndTheScopeOfProphecy
open Catalog

def paragraph7 : List String := ["(ישעיהו", "ח,", "ז)", "ולכן", "הנה", "ה'", "מעלה", "עליהם", "את", "מי", "הנהר", "העצומים", "והרבים", "את", "מלך", "אשור", "וכתיב", "(ישעיהו", "ח,", "ח)", "וחלף", "ביהודה", "שטף", "ועבר", "עד", "צואר", "יגיע"]
def paragraph8 : List String := ["אלא", "מ\"ט", "איעניש", "נביא", "אעשרת", "השבטים", "איתנבי", "איהו", "יהיב", "דעתיה", "על", "כולה", "ירושלים", "בא", "נביא", "וא\"ל", "(ישעיהו", "ח,", "כג)", "כי", "לא", "מועף", "לאשר", "מוצק", "לה", "א\"ר", "אלעזר", "בר", "ברכיה", "אין", "נמסר", "עם", "עייף", "בתורה", "ביד", "מי", "המציק", "לו"]
def paragraph9 : List String := ["מאי", "(ישעיהו", "ח,", "כג)", "כעת", "הראשון", "הקל", "ארצה", "זבולון", "וארצה", "נפתלי", "והאחרון", "הכביד", "דרך", "הים", "עבר", "הירדן", "גליל", "הגוים", "לא", "כראשונים", "שהקלו", "מעליהם", "עול", "תורה", "אבל", "אחרונים", "שהכבידו", "עליהן", "עול", "תורה", "וראויין", "הללו", "לעשות", "להם", "נס", "כעוברי", "הים", "וכדורכי", "הירדן", "אם", "חוזר", "בו", "מוטב", "ואם", "לאו", "אני", "אעשה", "לו", "גליל", "בגוים"]
def paragraph10 : List String := ["(דברי", "הימים", "ב", "לב,", "א)", "אחרי", "הדברים", "והאמת", "האלה", "בא", "סנחריב", "מלך", "אשור", "ויבא", "ביהודה", "ויחן", "על", "הערים", "הבצורות", "ויאמר", "לבקעם", "אליו", "האי", "רישנא", "להאי", "פרדשנא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev exceedsScope (tribes jerusalem : Bool) := (tribes || jerusalem) && jerusalem
abbrev protectedPeople (studyWeariness oppressor : Bool) := studyWeariness && oppressor

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 0).take 1 = ["(ישעיהו"]) else
  if p = «rabbi-elazar-b-berekhya» then decide ((words.drop 53).take 3 = ["אלעזר", "בר", "ברכיה"]) else
  if p = «sennacherib» then decide ((words.drop 126).take 1 = ["סנחריב"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «isaiah» = true ∧
     inPassage «rabbi-elazar-b-berekhya» = true ∧
     inPassage «sennacherib» = true ∧
     (words.drop 30).take 10 = ["נביא", "אעשרת", "השבטים", "איתנבי", "איהו", "יהיב", "דעתיה", "על", "כולה", "ירושלים"] ∧
     (words.drop 125).take 4 = ["בא", "סנחריב", "מלך", "אשור"]) ∧
    (exceedsScope t true = true ∧ exceedsScope t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (o : Bool) :
    (inPassage «isaiah» = true ∧
     inPassage «rabbi-elazar-b-berekhya» = true ∧
     inPassage «sennacherib» = true ∧
     (words.drop 56).take 9 = ["אין", "נמסר", "עם", "עייף", "בתורה", "ביד", "מי", "המציק", "לו"] ∧
     (words.drop 90).take 6 = ["אבל", "אחרונים", "שהכבידו", "עליהן", "עול", "תורה"]) ∧
    (protectedPeople true o ≠ protectedPeople false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TenTribesAndTheScopeOfProphecy
