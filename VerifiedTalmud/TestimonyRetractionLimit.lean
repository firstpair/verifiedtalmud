import VerifiedTalmud.Catalog
/-! 44b:10–13. In the discussion following Rabbi Yehuda’s position, compare a proposed exception for explained retractions with the rule barring a second deposition. Model only the effect of this bar. Even a reasoned withdrawal does not overcome the bar once the testimony has been delivered. This does not model other grounds of review. -/
namespace Talmud.TestimonyRetractionLimit
open Catalog

def paragraph10 : List String := ["אם", "אינו", "יודע", "להתוודות", "כו'", "רבי", "יהודה", "אומר", "כו'", "לנקות", "עצמן:", "וינקו", "עצמן", "כדי", "שלא", "להוציא", "לעז", "על", "בתי", "דינין", "ועל", "העדים"]
def paragraph11 : List String := ["ת\"ר", "מעשה", "באדם", "אחד", "שיצא", "ליהרג", "אמר", "אם", "יש", "בי", "עון", "זה", "לא", "תהא", "מיתתי", "כפרה", "לכל", "עונותי", "ואם", "אין", "בי", "עון", "זה", "תהא", "מיתתי", "כפרה", "לכל", "עונותי", "וב\"ד", "וכל", "ישראל", "מנוקין", "והעדים", "לא", "תהא", "להם", "מחילה", "לעולם", "וכששמעו", "חכמים", "בדבר", "אמרו", "להחזירו", "אי", "אפשר", "שכבר", "נגזרה", "גזירה", "אלא", "יהרג", "ויהא", "קולר", "תלוי", "בצואר", "עדים"]
def paragraph12 : List String := ["פשיטא", "כל", "כמיניה", "לא", "צריכא", "דקא", "הדרי", "בהו", "סהדי"]
def paragraph13 : List String := ["וכי", "הדרי", "בהו", "מאי", "הוי", "כיון", "שהגיד", "שוב", "אינו", "חוזר", "ומגיד", "לא", "צריכא", "דאע\"ג", "דקא", "יהבי", "טעמא", "למילתייהו", "(כי", "ההוא", "מעשה", "דבעיא", "מיכסא):"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev proposed (withdraw explain : Bool) := withdraw && explain
abbrev revised (already withdraw explain : Bool) := !already && proposed withdraw explain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  false

theorem textualCase (given w e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 82).take 4 = ["דקא", "הדרי", "בהו", "סהדי"] ∧
     (words.drop 91).take 6 = ["כיון", "שהגיד", "שוב", "אינו", "חוזר", "ומגיד"]) ∧
    (proposed w e ≠ revised given w e ↔ given = true ∧ w = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases given <;> cases w <;> cases e <;> decide

theorem consequence (given w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 99).take 5 = ["דאע\"ג", "דקא", "יהבי", "טעמא", "למילתייהו"]) ∧
    (revised given w true ≠ revised given w false ↔ given = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases given <;> cases w <;> decide

end Talmud.TestimonyRetractionLimit
