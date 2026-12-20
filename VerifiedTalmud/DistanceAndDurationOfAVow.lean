import VerifiedTalmud.Catalog
/-! 7a:1, 7a:2–4, 7a:6–7, 7a:8, 7a:13–14. The Sages of Caesarea require days to be the direct counting unit. Model variability and counting by days separately. A year counted in months fails even if the number of days varies. Use Rava’s reading involving someone already on the road to a named destination. A comparison expressing how long one term feels leaves the base term unchanged. Rav Pappa excludes a local count by parasangs. Compare two hypothetical equal short stages to the single journey under discussion. The later explanation by Rabba treats hairs as distinguishable units. Encode the explicit fixed-year expression by some number and the lifetime formula by none. Distinguish the legal categories without estimating remaining life. A separate positive undertaking carries a second ordinary term. Compare the rejected thirty-one day reading and the result of specifying only one ordinary term. -/
namespace Talmud.DistanceAndDurationOfAVow
open Catalog

def paragraph1 : List String := ["ואימא", "שנה", "מי", "מנינן", "ליומי", "והא", "רבנן", "דקיסרי", "אמרי", "מנין", "שאין", "מונין", "ימים", "לשנים", "שנאמר", "(שמות", "יב,", "ב)", "לחדשי", "השנה", "חדשים", "מחשבין", "לשנים", "ולא", "ימים", "לשנים:"]
def paragraph2 : List String := ["מתני׳", "אמר", "הריני", "נזיר", "אחת", "גדולה", "הריני", "נזיר", "אחת", "קטנה", "אפילו", "מכאן", "ועד", "סוף", "העולם", "נזיר", "שלשים", "יום:"]
def paragraph3 : List String := ["גמ׳", "אמאי", "והא", "מכאן", "ועד", "סוף", "העולם", "קאמר", "הכי", "קאמר", "אריכא", "לי", "הדא", "מילתא", "כמכאן", "ועד", "סוף", "העולם"]
def paragraph4 : List String := ["תנן", "הריני", "נזיר", "מכאן", "עד", "מקום", "פלוני", "אומדים", "כמה", "ימים", "מכאן", "ועד", "מקום", "פלוני", "פחות", "משלשים", "יום", "נזיר", "שלשים", "יום", "ואם", "לאו", "נזיר", "כמנין", "הימים", "ואימא", "הכא", "נמי", "אריכא", "לי", "הא", "מילתא", "כמכאן", "ועד", "מקום", "פלוני"]
def paragraph6 : List String := ["וליהוי", "כל", "אוונא", "ואוונא", "מי", "לא", "תנן", "הריני", "נזיר", "כעפר", "הארץ", "וכשער", "ראשי", "וכחול", "הים", "הרי", "זה", "נזיר", "עולם", "ומגלח", "אחד", "לשלשים", "יום"]
def paragraph7 : List String := ["כל", "מילתא", "דאית", "ביה", "קיצותא", "לא", "קתני"]
def paragraph8 : List String := ["והתניא", "הריני", "נזיר", "כל", "ימי", "חיי", "הריני", "נזיר", "עולם", "הרי", "זה", "נזיר", "עולם", "אפילו", "מאה", "שנה", "אפילו", "אלף", "שנים", "אין", "זה", "נזיר", "עולם", "אלא", "נזיר", "לעולם"]
def paragraph13 : List String := ["מתני׳", "הריני", "נזיר", "ויום", "אחד", "הריני", "נזיר", "ושעה", "אחת", "הריני", "נזיר", "אחת", "ומחצה", "ה\"ז", "נזיר", "שתים:"]
def paragraph14 : List String := ["גמ׳", "למה", "לי", "למיתנא", "כל", "הני", "צריכי", "דאי", "תנא", "הריני", "נזיר", "ויום", "אחד", "הכא", "הוא", "דאמרינן", "אין", "נזירות", "ליום", "א'", "אמטו", "להכי", "קמני", "תרתין", "אבל", "הריני", "נזיר", "ושעה", "אחת", "לימני", "ל'", "ואחד", "יום", "קמ\"ל"]
def context6bp10 : List String := ["אמר", "מר", "אי", "אלו", "הן", "ימים", "שצריכין", "למלאות", "הוי", "אומר", "שלשים", "ואימא", "שבת", "שבת", "מי", "איכא", "חסירותא"]
def context7ap5 : List String := ["אמר", "רבא", "שהחזיק", "בדרך", "וליהוי", "כל", "פרסה", "ופרסה", "אמר", "רב", "פפא", "באתרא", "דלא", "מני", "פרסי"]
def context7ap9 : List String := ["רבה", "אמר", "שאני", "שערות", "הואיל", "ומובדלות", "זו", "מזו"]
def context7bp1 : List String := ["ואי", "תנא", "שעה", "אחת", "משום", "דלא", "נחית", "לדוקא", "אבל", "אחת", "ומחצה", "דנחית", "לדוקא", "אימא", "לא", "לימני", "תרתי", "קמשמע", "לן", "כולהו", "נזיר", "שתים:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph13 ++ paragraph14

def journey (onRoad : Bool) (days : Nat) := if onRoad then max 30 days else 30
def classified (fixed : Option Nat) := fixed.isNone
def termPlus (positive : Bool) := 30 + if positive then 30 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context7ap5.drop 0).take 4 = ["אמר", "רבא", "שהחזיק", "בדרך"]) else
  if p = «rav-pappa» then decide ((context7ap5.drop 8).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbah-b-nachmani» then decide ((context7ap9.drop 0).take 4 = ["רבה", "אמר", "שאני", "שערות"]) else
  false

theorem year (varies : Bool) :
    ((context6bp10.drop 2).take 6 = ["אי", "אלו", "הן", "ימים", "שצריכין", "למלאות"] ∧
     (words.drop 20).take 6 = ["חדשים", "מחשבין", "לשנים", "ולא", "ימים", "לשנים:"]) ∧
    ((varies && false) = false ∧ ((varies && true) = true ↔ varies = true)) := by
  refine ⟨by decide, ?_⟩
  cases varies <;> decide

theorem destination (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 37).take 4 = ["מכאן", "ועד", "סוף", "העולם"] ∧
     (words.drop 54).take 4 = ["אריכא", "לי", "הדא", "מילתא"] ∧
     (words.drop 69).take 7 = ["אומדים", "כמה", "ימים", "מכאן", "ועד", "מקום", "פלוני"]) ∧
    (journey true n ≠ journey false n ↔ 30 < n) := by
  refine ⟨by decide, ?_⟩
  simp [journey] <;> omega

theorem stations (n : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 98).take 4 = ["וליהוי", "כל", "אוונא", "ואוונא"] ∧
     (words.drop 121).take 7 = ["כל", "מילתא", "דאית", "ביה", "קיצותא", "לא", "קתני"]) ∧
    (0 < n → n < 30 → journey true (2*n) < 2 * journey true n) := by
  refine ⟨by decide, ?_⟩
  simp [journey] <;> omega

theorem fixed (n : Nat) :
    ((words.drop 141).take 13 = ["אפילו", "מאה", "שנה", "אפילו", "אלף", "שנים", "אין", "זה", "נזיר", "עולם", "אלא", "נזיר", "לעולם"]) ∧
    (classified (some (100+n)) = false ∧ classified none = true) := by
  refine ⟨by decide, ?_⟩
  simp [classified]

theorem addedUnit :
    ((context7bp1.drop 17).take 5 = ["קמשמע", "לן", "כולהו", "נזיר", "שתים:"] ∧
     (words.drop 155).take 8 = ["הריני", "נזיר", "ויום", "אחד", "הריני", "נזיר", "ושעה", "אחת"] ∧
     (words.drop 186).take 3 = ["אין", "נזירות", "ליום"]) ∧
    (termPlus true = 60 ∧ termPlus true > 31 ∧ termPlus false = 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DistanceAndDurationOfAVow
