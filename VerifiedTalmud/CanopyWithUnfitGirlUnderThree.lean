import VerifiedTalmud.Catalog
/-! 57b:1–5. The first flag marks disqualification by the canopy alone, the second Rav’s view that a canopy counts for women unfit for priests, the third an age of three years and a day. Shmuel reports that Rav (called Abba) concedes the young girl: with no legal intercourse there is no canopy. Rava’s inference from the baraita: intercourse disqualifies a girl of that age; Shmuel and Rav differ only over the canopy. -/
namespace Talmud.CanopyWithUnfitGirlUnderThree
open Catalog

def paragraph1 : List String := ["יש", "חופה", "לפסולות", "ושמואל", "אמר", "אין", "חופה", "לפסולות"]
def paragraph2 : List String := ["אמר", "שמואל", "ומודה", "לי", "אבא", "בתינוקת", "פחותה", "מבת", "שלש", "שנים", "ויום", "אחד", "הואיל", "ואין", "לה", "ביאה", "אין", "לה", "חופה"]
def paragraph3 : List String := ["אמר", "רבא", "אף", "אנן", "נמי", "תנינא", "בת", "שלש", "שנים", "ויום", "אחד", "מתקדשת", "בביאה", "ואם", "בא", "עליה", "יבם", "קנאה", "וחייבין", "עליה", "משום", "אשת", "איש", "ומטמאה", "את", "בועלה", "לטמא", "משכב", "תחתון", "כעליון"]
def paragraph4 : List String := ["נשאת", "לכהן", "אוכלת", "בתרומה", "בא", "עליה", "אחד", "מכל", "הפסולין", "פסלה"]
def paragraph5 : List String := ["בת", "שלש", "שנים", "ויום", "אחד", "הוא", "דמפסלה", "בביאה", "מפסלה", "בחופה", "הא", "פחותה", "מבת", "שלש", "שנים", "ויום", "אחד", "דלא", "מפסלה", "בביאה", "לא", "מפסלה", "נמי", "בחופה", "שמע", "מינה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev disqualifies (byCanopy ravView atLeastThreeYearsAndDay : Bool) := atLeastThreeYearsAndDay && (!byCanopy || ravView)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["ושמואל"]) else
  if p = «rav» then decide ((words.drop 12).take 1 = ["אבא"]) else
  if p = «rava» then decide ((words.drop 28).take 1 = ["רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 7 = ["הואיל", "ואין", "לה", "ביאה", "אין", "לה", "חופה"]) ∧
    (disqualifies true r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 67).take 10 = ["בת", "שלש", "שנים", "ויום", "אחד", "הוא", "דמפסלה", "בביאה", "מפסלה", "בחופה"]) ∧
    (disqualifies false r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CanopyWithUnfitGirlUnderThree
