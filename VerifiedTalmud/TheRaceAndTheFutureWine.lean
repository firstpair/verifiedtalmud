import VerifiedTalmud.Catalog
/-! 25a:10, 25a:11, 25a:15. In the answer to Rav Hoshaya, Rav Yehuda invokes Rabbi Yoḥanan. When arrival follows slaughter, the winner cannot add anyone to the offering. Prior enrollment then completely determines participation. The reported difference concerns promptness. With enrollment fixed in advance, changing the winner leaves participation unchanged, even if the order becomes known earlier. In Rav Mesharshiyya’s objection to Rava, two, ten and nine specify the planned portions. In this comparison Rabbi Meir accepts immediate use and Rabbi Yehuda, Rabbi Yosei and Rabbi Shimon forbid it. Isolate future identification with other conditions fixed. -/
namespace Talmud.TheRaceAndTheFutureWine
open Catalog

def paragraph10 : List String := ["דיקא", "נמי", "דקתני", "כיון", "שנכנס", "ראשון", "ראשו", "ורובו", "זכה", "בחלקו", "ומזכה", "את", "אחיו", "עמו", "אי", "אמרת", "בשלמא", "דאמנינהו", "מעיקרא", "שפיר", "אלא", "אי", "אמרת", "דלא", "אמנינהו", "לאחר", "שחיטה", "מי", "קמיתמנו", "והתנן", "נמנין", "ומושכין", "ידיהן", "ממנו", "עד", "שישחט"]
def paragraph11 : List String := ["תניא", "נמי", "הכי", "מעשה", "וקדמו", "בנות", "לבנים", "ונמצאו", "בנות", "זריזות", "ובנים", "שפלים"]
def paragraph15 : List String := ["תולה", "בדעת", "עצמו", "לית", "ליה", "ברירה", "דתניא", "הלוקח", "יין", "מבין", "הכותים", "אומר", "שני", "לוגין", "שאני", "עתיד", "להפריש", "הרי", "הן", "תרומה", "עשרה", "מעשר", "ראשון", "תשעה", "מעשר", "שני"]
def context25ap9 : List String := ["אמר", "ליה", "הושעיא", "ברי", "מה", "ענין", "פסחים", "אצל", "גיטין", "הא", "אתמר", "עלה", "א\"ר", "יוחנן", "כדי", "לזרזן", "במצות"]
def context25ap7 : List String := ["בעא", "מיניה", "רב", "הושעיא", "מרב", "יהודה", "אמר", "ללבלר", "כתוב", "לאיזו", "שתצא", "בפתח", "תחילה", "מהו", "אמר", "ליה", "תניתוה", "יתר", "מיכן", "אמר", "ללבלר", "כתוב", "לאיזו", "שארצה", "אגרש", "פסול", "לגרש", "בו", "אלמא", "אין", "ברירה"]
def context25ap14 : List String := ["א\"ל", "רב", "משרשיא", "לרבא", "והא", "רבי", "יהודה", "דתולה", "בדעת", "עצמו", "לית", "ליה", "ברירה", "ותולה", "בדעת", "אחרים", "אית", "ליה", "ברירה"]
def context25bp1 : List String := ["ומיחל", "ושותה", "מיד", "דברי", "ר\"מ", "רבי", "יהודה", "ורבי", "יוסי", "ורבי", "שמעון", "אוסרין"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph15

def entered (enrolled won beforeSlaughter : Bool) := enrolled || (won && beforeSlaughter)
def mayDrink (priorDesignation futureAccepted : Bool) := priorDesignation || futureAccepted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context25ap9.drop 13).take 3 = ["יוחנן", "כדי", "לזרזן"]) else
  if p = «rav-hoshaya» then decide ((context25ap9.drop 2).take 2 = ["הושעיא", "ברי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context25ap7.drop 4).take 2 = ["מרב", "יהודה"]) else
  if p = «rav-mesharshiya» then decide ((context25ap14.drop 1).take 2 = ["רב", "משרשיא"]) else
  if p = «rava» then decide ((context25ap14.drop 3).take 1 = ["לרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context25ap14.drop 5).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((context25bp1.drop 3).take 2 = ["דברי", "ר\"מ"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context25bp1.drop 7).take 2 = ["ורבי", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((context25bp1.drop 9).take 3 = ["ורבי", "שמעון", "אוסרין"]) else
  false

theorem deadline (e first : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 17).take 3 = ["דאמנינהו", "מעיקרא", "שפיר"] ∧
     (words.drop 30).take 6 = ["נמנין", "ומושכין", "ידיהן", "ממנו", "עד", "שישחט"]) ∧
    (entered e first false = e ∧ entered false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases first <;> decide

theorem incentive (early : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 8 = ["וקדמו", "בנות", "לבנים", "ונמצאו", "בנות", "זריזות", "ובנים", "שפלים"]) ∧
    (entered true true early = entered true false early ∧ entered true false early = true) := by
  refine ⟨by decide, ?_⟩
  cases early <;> decide

theorem selfChoice (fixed : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 48).take 6 = ["תולה", "בדעת", "עצמו", "לית", "ליה", "ברירה"] ∧
     (words.drop 60).take 14 = ["שני", "לוגין", "שאני", "עתיד", "להפריש", "הרי", "הן", "תרומה", "עשרה", "מעשר", "ראשון", "תשעה", "מעשר", "שני"]) ∧
    (2+10+9 = 21 ∧ (mayDrink fixed true ≠ mayDrink fixed false ↔ fixed = false)) := by
  refine ⟨by decide, ?_⟩
  cases fixed <;> decide

end Talmud.TheRaceAndTheFutureWine
