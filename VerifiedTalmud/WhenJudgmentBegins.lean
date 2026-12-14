import VerifiedTalmud.Catalog
/-! 10a:3–4. A true flag means each has its own time, the view set against Rava’s remark. The first flag means the judges were already sitting on a case. Then the opening of the litigants counts; otherwise the judges’ wrapping does. Rav Yirmeya of this dispute is taken as the Rabbi Yirmeya named just before. -/
namespace Talmud.WhenJudgmentBegins
open Catalog

def paragraph3 : List String := ["רבא", "חזייה", "לרב", "המנונא", "דקא", "מאריך", "בצלותיה", "אמר", "מניחין", "חיי", "עולם", "ועוסקים", "בחיי", "שעה", "והוא", "סבר", "זמן", "תפלה", "לחוד", "וזמן", "תורה", "לחוד", "ר'", "ירמיה", "הוה", "יתיב", "קמיה", "דר'", "זירא", "והוו", "עסקי", "בשמעתא", "נגה", "לצלויי", "והוה", "קא", "מסרהב", "ר'", "ירמיה", "קרי", "עליה", "ר'", "זירא", "(משלי", "כח,", "ט)", "מסיר", "אזנו", "משמוע", "תורה", "גם", "תפלתו", "תועבה"]
def paragraph4 : List String := ["מאימתי", "התחלת", "דין", "רב", "ירמיה", "ורבי", "יונה", "חד", "אמר", "משיתעטפו", "הדיינין", "וחד", "אמר", "משיפתחו", "בעלי", "דינים", "ולא", "פליגי", "הא", "דעסקי", "ואתו", "בדינא", "הא", "דלא", "עסקי", "ואתו", "בדינא"]

def words : List String := paragraph3 ++ paragraph4
abbrev clash (separateTimes : Bool) := !separateTimes
abbrev begun (engaged wrapped opened : Bool) := if engaged then opened else wrapped

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 23).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 28).take 1 = ["זירא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 59).take 1 = ["יונה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 16).take 6 = ["זמן", "תפלה", "לחוד", "וזמן", "תורה", "לחוד"]) ∧
    (clash s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 62).take 2 = ["משיתעטפו", "הדיינין"] ∧
     (words.drop 66).take 3 = ["משיפתחו", "בעלי", "דינים"]) ∧
    (begun true w o = o ∧ begun false w o = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

end Talmud.WhenJudgmentBegins
