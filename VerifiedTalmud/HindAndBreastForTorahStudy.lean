import VerifiedTalmud.Catalog
/-! 54b:2–3. The first flag marks Torah, the second the first hour. What is not Torah is cherished only at first. The first flag marks a nursing child, the second its searching; whenever it searches it finds milk, as one who meditates on Torah finds meaning. -/
namespace Talmud.HindAndBreastForTorahStudy
open Catalog

def paragraph2 : List String := ["א\"ר", "שמואל", "בר", "נחמני", "מאי", "דכתיב", "(משלי", "ה,", "יט)", "אילת", "אהבים", "ויעלת", "חן", "וגו'", "למה", "נמשלו", "דברי", "תורה", "לאילת", "לומר", "לך", "מה", "אילה", "רחמה", "צר", "וחביבה", "על", "בועלה", "כל", "שעה", "ושעה", "כשעה", "ראשונה", "אף", "דברי", "תורה", "חביבין", "על", "לומדיהן", "כל", "שעה", "ושעה", "כשעה", "ראשונה"]
def paragraph3 : List String := ["ויעלת", "חן", "שמעלת", "חן", "על", "לומדיה", "דדיה", "ירווך", "בכל", "עת", "למה", "נמשלו", "דברי", "תורה", "כדד", "מה", "דד", "זה", "כל", "זמן", "שהתינוק", "ממשמש", "בו", "מוצא", "בו", "חלב", "אף", "דברי", "תורה", "כל", "זמן", "שאדם", "הוגה", "בהן", "מוצא", "בהן", "טעם"]

def words : List String := paragraph2 ++ paragraph3
abbrev cherishedAsFirst (isTorah firstHour : Bool) := isTorah || firstHour
abbrev findsMilk (nursing searches : Bool) := nursing && searches

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 4 = ["שמואל", "בר", "נחמני", "מאי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 33).take 11 = ["אף", "דברי", "תורה", "חביבין", "על", "לומדיהן", "כל", "שעה", "ושעה", "כשעה", "ראשונה"]) ∧
    (cherishedAsFirst false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 62).take 8 = ["כל", "זמן", "שהתינוק", "ממשמש", "בו", "מוצא", "בו", "חלב"]) ∧
    (findsMilk true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HindAndBreastForTorahStudy
