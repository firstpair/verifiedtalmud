import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 109b:14–17. The first flag says Rabbi Meir’s version is followed, the second that the altar was built. In his version the offerings were idolatrous; in Rabbi Yehuda’s they were for the sake of Heaven. Onias is the catalog entry for the founder of the temple in Egypt, whose Jerusalem Talmud spelling is נחוניון; identification assumed. If one who fled the high priesthood was so overcome by jealousy, all the more one who seeks such office. The first flag says the lesser case occurred, the second that the greater desire is present. -/
namespace Talmud.OniasAltarInAlexandria
open Catalog

def paragraph14 : List String := ["בקשו", "אחיו", "הכהנים", "להרגו", "רץ", "מפניהם", "ורצו", "אחריו", "הלך", "לאלכסנדריא", "של", "מצרים", "ובנה", "שם", "מזבח", "והעלה", "עליו", "לשום", "עבודת", "כוכבים", "וכששמעו", "חכמים", "בדבר", "אמרו", "מה", "זה", "שלא", "ירד", "לה", "כך", "היורד", "לה", "על", "אחת", "כמה", "וכמה", "דברי", "רבי", "מאיר"]
def paragraph15 : List String := ["אמר", "לו", "רבי", "יהודה", "לא", "כך", "היה", "מעשה", "אלא", "לא", "קיבל", "עליו", "חוניו", "שהיה", "שמעי", "אחיו", "גדול", "ממנו", "שתי", "שנים", "ומחצה", "ואף", "על", "פי", "כן", "נתקנא", "בו", "חוניו", "בשמעי", "אחיו", "אמר", "לו", "בא", "ואלמדך", "סדר", "עבודה", "והלבישו", "באונקלי", "וחגרו", "בצילצול", "והעמידו", "אצל", "המזבח", "אמר", "להם", "לאחיו", "הכהנים", "ראו", "מה", "נדר", "זה", "וקיים", "לאהובתו", "אותו", "היום", "שישתמש", "בכהונה", "גדולה", "אלבוש", "באונקלי", "שליכי", "ואחגור", "בצילצול", "שליכי"]
def paragraph16 : List String := ["בקשו", "אחיו", "הכהנים", "להרגו", "סח", "להם", "כל", "המאורע", "בקשו", "להרוג", "את", "חוניו", "רץ", "מפניהם", "ורצו", "אחריו", "רץ", "לבית", "המלך", "ורצו", "אחריו", "כל", "הרואה", "אותו", "אומר", "זה", "הוא", "זה", "הוא", "הלך", "לאלכסנדריא", "של", "מצרים", "ובנה", "שם", "מזבח", "והעלה", "עליו", "לשם", "שמים", "שנאמר", "(ישעיהו", "יט,", "יט)", "(והיה)", "ביום", "ההוא", "יהיה", "מזבח", "לה'", "בתוך", "ארץ", "מצרים", "ומצבה", "אצל", "גבולה", "לה'"]
def paragraph17 : List String := ["וכששמעו", "חכמים", "בדבר", "אמרו", "ומה", "זה", "שברח", "ממנה", "כך", "המבקש", "לירד", "לה", "על", "אחת", "כמה", "וכמה:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev idolAltar (meirVersion built : Bool) : Bool := meirVersion && built
abbrev worse (lesserDid greaterSeeks : Bool) : Bool := lesserDid && greaterSeeks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 36).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 39).take 4 = ["אמר", "לו", "רבי", "יהודה"]) else
  if p = «חוניו» then decide ((words.drop 111).take 4 = ["בקשו", "להרוג", "את", "חוניו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph16.drop 41).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (b : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «חוניו» = true ∧
     (words.drop 15).take 5 = ["והעלה", "עליו", "לשום", "עבודת", "כוכבים"]) ∧
    (idolAltar true true = true ∧ idolAltar false b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (g : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «חוניו» = true ∧
     (words.drop 164).take 8 = ["ומה", "זה", "שברח", "ממנה", "כך", "המבקש", "לירד", "לה"]) ∧
    (worse true true = true ∧ worse false g = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.OniasAltarInAlexandria
