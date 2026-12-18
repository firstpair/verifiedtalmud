import VerifiedTalmud.Catalog
/-! 43b:3–4. Model the mishna’s reading of this day after Achan’s confession. It separates the present judgment from the World-to-Come. Compare prompting the exception when the person knows the testimony was fabricated with the Sages’ refusal to prompt it because others could imitate the disclaimer. Voluntary speech is outside the model. -/
namespace Talmud.AchanAndTheScopeOfTheConfession
open Catalog

def paragraph3 : List String := ["מתני׳", "היה", "רחוק", "מבית", "הסקילה", "כעשר", "אמות", "אומרים", "לו", "התודה", "שכן", "דרך", "כל", "המומתין", "מתודין", "שכל", "המתודה", "יש", "לו", "חלק", "לעוה\"ב", "שכן", "מצינו", "בעכן", "שאמר", "לו", "יהושע", "(יהושע", "ז,", "יט)", "בני", "שים", "נא", "כבוד", "[לה']", "אלהי", "ישראל", "ותן", "לו", "תודה", "(יהושע", "ז,", "כ)", "ויען", "עכן", "את", "יהושע", "ויאמר", "אמנה", "אנכי", "חטאתי", "וכזאת", "וכזאת", "וגו'", "ומנין", "שכיפר", "לו", "וידויו", "שנאמר", "(יהושע", "ז,", "כה)", "ויאמר", "יהושע", "מה", "עכרתנו", "יעכרך", "ה'", "ביום", "הזה", "ביום", "הזה", "אתה", "עכור", "ואי", "אתה", "עכור", "לעולם", "הבא"]
def paragraph4 : List String := ["ואם", "אינו", "יודע", "להתוודות", "אומרים", "לו", "אמור", "תהא", "מיתתי", "כפרה", "על", "כל", "עונותי", "ר'", "יהודה", "אומר", "אם", "היה", "יודע", "שהוא", "מזומם", "אומר", "תהא", "מיתתי", "כפרה", "על", "כל", "עונותי", "חוץ", "מעון", "זה", "אמרו", "לו", "א\"כ", "יהו", "כל", "אדם", "אומר", "כן", "כדי", "לנקות", "עצמו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev trouble1537 (today future : Bool) := today && !future
abbrev exception1537 (permit knows : Bool) := permit && knows

def inPassage (p : Person) : Bool :=
  if p = «achan» then decide ((words.drop 23).take 1 = ["בעכן"]) else
  if p = «joshua» then decide ((words.drop 25).take 2 = ["לו", "יהושע"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 92).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «achan» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 43).take 4 = ["ויען", "עכן", "את", "יהושע"] ∧
     (words.drop 70).take 9 = ["ביום", "הזה", "אתה", "עכור", "ואי", "אתה", "עכור", "לעולם", "הבא"]) ∧
    (trouble1537 t f = true ↔ t = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (k : Bool) :
    (inPassage «achan» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 95).take 5 = ["אם", "היה", "יודע", "שהוא", "מזומם"] ∧
     (words.drop 107).take 3 = ["חוץ", "מעון", "זה"] ∧
     (words.drop 113).take 8 = ["יהו", "כל", "אדם", "אומר", "כן", "כדי", "לנקות", "עצמו:"]) ∧
    (exception1537 true k ≠ exception1537 false k ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.AchanAndTheScopeOfTheConfession
