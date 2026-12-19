import VerifiedTalmud.Catalog
/-! 35a:8–10, 35a:13–15, 35a:18. Liquid blood need not interpose. Stained clothing remains a problem for service, motivating wood transport as the non-service case and raised walkways for the service. Restrict the model to the listed exclusions from qualifying consumption. Even with the other rite conditions met they cannot generate piggul in this way. Vary transmission from fats to bulls. Both views agree without intent concerning the fats. Only one extends its effect beyond the fats themselves. -/
namespace Talmud.BloodOnTheFloorAndIntent
open Catalog

def paragraph8 : List String := ["והא", "דם", "הוי", "חציצה", "לח", "הוא", "ולא", "הוי", "חציצה", "דתנן", "הדם", "והדיו", "והדבש", "והחלב", "יבישין", "חוצצין", "לחין", "אין", "חוצצין"]
def paragraph9 : List String := ["והא", "קא", "מיתווסי", "מאנייהו", "ותנן", "היו", "בגדיו", "מטושטשין", "ועבד", "עבודתו", "פסולה", "וכי", "תימא", "דמדלו", "להו", "והתניא", "(ויקרא", "ו,", "ג)", "מדו", "כמדתו", "שלא", "יחסר", "ושלא", "יותיר", "בהולכת", "אברים", "לכבש", "דלאו", "עבודה", "היא"]
def paragraph10 : List String := ["ולא", "והתניא", "(ויקרא", "א,", "יג)", "והקריב", "הכהן", "את", "הכל", "זו", "הולכת", "אברים", "לכבש", "אלא", "בהולכת", "עצים", "למערכה", "דלאו", "עבודה", "היא", "ולעבודה", "היכי", "אזלי", "אזלי", "אאיצטבי:"]
def paragraph13 : List String := ["השוחט", "את", "הזבח", "לאכול", "כזית", "מן", "העור", "ומן", "הרוטב", "ומן", "הקיפה", "ומן", "האלל", "ומן", "העצמות", "ומן", "הגידין", "ומן", "הקרנים", "ומן", "הטלפים", "חוץ", "לזמנו", "וחוץ", "למקומו", "כשר", "ואין", "חייבין", "עליהן", "משום", "פיגול", "ונותר", "וטמא"]
def paragraph14 : List String := ["השוחט", "את", "המוקדשין", "לאכול", "שליל", "או", "שיליא", "בחוץ", "לא", "פיגל", "המולק", "את", "התורין", "לאכול", "ביציהן", "בחוץ", "לא", "פיגל"]
def paragraph15 : List String := ["חלב", "מוקדשין", "וביצי", "תורין", "אין", "חייבין", "עליהן", "משום", "פיגול", "ונותר", "וטמא:"]
def paragraph18 : List String := ["לימא", "מסייע", "ליה", "ושוים", "שאם", "חישב", "באכילת", "פרים", "ובשריפתן", "לא", "עשה", "ולא", "כלום", "מאי", "לאו", "הא", "חישב", "באימורים", "נתפגלו", "פרים", "לא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph18
def context35ap7 : List String := ["אמר", "להם", "רבי", "יהודה", "לדבריכם", "למה", "פוקקין", "העזרה", "אמרו", "לו", "שבח", "הוא", "לבני", "אהרן", "שיהלכו", "עד", "ארכובותיהן", "בדם"]
def context35ap16 : List String := ["גמ׳", "אמר", "רבי", "אלעזר", "פיגל", "בזבח", "נתפגל", "השליל", "בשליל", "לא", "נתפגל", "הזבח", "פיגל", "באלל", "נתפגלה", "מוראה", "במוראה", "לא", "נתפגל", "אלל"]
def context35ap17 : List String := ["פיגל", "באימורין", "נתפגלו", "פרים", "בפרים", "לא", "נתפגלו", "אימורים"]
def context35bp1 : List String := ["הא", "חישב", "באימורין", "נתפגלו", "אימורין", "עצמן:"]
def pathClear (dry work stained : Bool) := !dry && !(work && stained)
def piggul (food validRite : Bool) := food && validRite
def reaches (fatIntent transmits : Bool) := (fatIntent,fatIntent && transmits)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context35ap7.drop 0).take 8 = ["אמר", "להם", "רבי", "יהודה", "לדבריכם", "למה", "פוקקין", "העזרה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context35ap16.drop 1).take 5 = ["אמר", "רבי", "אלעזר", "פיגל", "בזבח"]) else
  false

theorem wetFloor  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 3 = ["לחין", "אין", "חוצצין"] ∧
     (words.drop 25).take 2 = ["בגדיו", "מטושטשין"] ∧
     (words.drop 64).take 3 = ["בהולכת", "עצים", "למערכה"]) ∧
    (pathClear false true true = false ∧ pathClear false false true = true ∧ pathClear false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem excludedParts (rite : Bool) :
    ((words.drop 92).take 4 = ["ומן", "הקרנים", "ומן", "הטלפים"] ∧
     (words.drop 111).take 4 = ["לאכול", "שליל", "או", "שיליא"] ∧
     (words.drop 126).take 4 = ["חלב", "מוקדשין", "וביצי", "תורין"]) ∧
    (piggul false rite = false) := by
  refine ⟨by decide, ?_⟩
  cases rite <;> decide

theorem converseNotForced (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 152).take 6 = ["הא", "חישב", "באימורים", "נתפגלו", "פרים", "לא"]) ∧
    (((context35ap17.drop 0).take 4 = ["פיגל", "באימורין", "נתפגלו", "פרים"] ∧ (context35bp1.drop 3).take 3 = ["נתפגלו", "אימורין", "עצמן:"]) ∧ (reaches false t = (false,false) ∧ (reaches true t).2 = t)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BloodOnTheFloorAndIntent
