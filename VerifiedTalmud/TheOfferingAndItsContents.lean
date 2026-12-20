import VerifiedTalmud.Catalog
/-! 35b:3–4, 35b:13, 35b:14. The first clause can concern the altar portions while the latter concerns meat. Let each flag indicate meat as the subject. Only a shared subject supports the proposed reading of both as meat. In Rava’s argument, compare one qualifying thought directed at the offering with the same thought directed exclusively at the dependent part. Only the first transmits the status to the part. Rabbi Ḥiyya bar Abba reports Rabbi Yoḥanan’s qualifications. Test the specified eye blemish and require that consecration preceded the defect. -/
namespace Talmud.TheOfferingAndItsContents
open Catalog

def paragraph3 : List String := ["מאי", "לאו", "לינת", "בשר", "וש\"מ", "מגו", "דפסלה", "בלינה", "פסלה", "בה", "מחשבה"]
def paragraph4 : List String := ["לא", "לינת", "אימורים", "הא", "מדקתני", "סיפא", "כולן", "מועלין", "בהן", "על", "בית", "הדשן", "עד", "שיותך", "הבשר", "מכלל", "דרישא", "לינת", "בשר", "מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא", "רישא", "אימורים", "וסיפא", "בשר"]
def paragraph13 : List String := ["אלא", "לאו", "ש\"מ", "כאן", "מחמת", "הזבח", "כאן", "מחמת", "עצמן", "ש\"מ:"]
def paragraph14 : List String := ["תנן", "התם", "ובעלי", "מומין", "ר\"ע", "מכשיר", "בבעלי", "מומים"]
def context35bp11 : List String := ["רבא", "אמר", "אף", "אנן", "נמי", "תנינא", "השוחט", "את", "המוקדשים", "לאכול", "שליל", "או", "שיליא", "בחוץ", "לא", "פיגל", "והמולק", "את", "התורים", "לאכול", "ביציהם", "בחוץ", "לא", "פיגל"]
def context35bp15 : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "לא", "הכשיר", "ר\"ע", "אלא", "בדוקין", "שבעין", "הואיל", "וכשירים", "בעופות", "והוא", "שקדם", "הקדישה", "את", "מומה"]
def context35bp2 : List String := ["ת\"ש", "פרים", "הנשרפים", "ושעירים", "הנשרפים", "מועלין", "בהן", "משהוקדשו", "נשחטו", "הוכשרו", "ליפסל", "בטבול", "יום", "ובמחוסר", "כיפורים", "ובלינה"]
def context35bp12 : List String := ["והדר", "תני", "חלב", "המוקדשין", "וביצי", "תורים", "אין", "חייב", "עליהן", "משום", "פיגול", "נותר", "וטמא", "הא", "שליל", "ושיליא", "חייבים"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph13 ++ paragraph14

def transmitted (whole targetsPart : Bool) := whole && !targetsPart
def allowedBlemish (eye earlier : Bool) := eye && earlier

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context35bp11.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 54).take 1 = ["ר\"ע"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((context35bp15.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context35bp15.drop 5).take 1 = ["יוחנן"]) else
  false

theorem differentSubjects (first second : Bool) :
    ((context35bp2.drop 1).take 4 = ["פרים", "הנשרפים", "ושעירים", "הנשרפים"] ∧
     (words.drop 0).take 4 = ["מאי", "לאו", "לינת", "בשר"] ∧
     (words.drop 36).take 4 = ["רישא", "אימורים", "וסיפא", "בשר"]) ∧
    ((first && second) ≠ second ↔ first = false ∧ second = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases second <;> decide

theorem directionOfEffect (t : Bool) :
    (inPassage «rava» = true ∧
     (context35bp12.drop 13).take 4 = ["הא", "שליל", "ושיליא", "חייבים"] ∧
     (words.drop 43).take 6 = ["כאן", "מחמת", "הזבח", "כאן", "מחמת", "עצמן"]) ∧
    (transmitted t false ≠ transmitted t true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem limitedBlemish (e before : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context35bp15.drop 15).take 5 = ["והוא", "שקדם", "הקדישה", "את", "מומה"] ∧
     (words.drop 54).take 4 = ["ר\"ע", "מכשיר", "בבעלי", "מומים"]) ∧
    (allowedBlemish e before ≠ e ↔ e = true ∧ before = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases before <;> decide

end Talmud.TheOfferingAndItsContents
