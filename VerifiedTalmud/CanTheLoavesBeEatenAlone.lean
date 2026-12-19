import VerifiedTalmud.Catalog
/-! 46b:18–20. Rabba appeals to the priests’ argument quoted by Rabban Yoḥanan ben Zakkai. If accompaniment suffices to remove the objection as for thanksgiving bread, only loaves offered alone can generate that objection. Abaye distinguishes the two loaves by their designation as a meal offering. This supplies a reading on which the question still arises with the animal and the inference to loaves alone fails. -/
namespace Talmud.CanTheLoavesBeEatenAlone
open Catalog

def paragraph18 : List String := ["(ויקרא", "ו,", "טז)", "וכל", "מנחת", "כהן", "כליל", "תהיה", "לא", "תאכל", "הואיל", "ועומר", "ושתי", "הלחם", "ולחם", "הפנים", "שלנו", "הן", "היאך", "נאכלין"]
def paragraph19 : List String := ["הני", "שתי", "הלחם", "היכי", "דמי", "אילימא", "בבאות", "עם", "הזבח", "אטו", "תודה", "ולחמה", "מי", "לא", "מנדבי", "כהנים", "ואכלי", "להו"]
def paragraph20 : List String := ["אלא", "לאו", "בבאות", "בפני", "עצמן", "וקתני", "היאך", "הן", "נאכלין", "אלמא", "לאכילה", "אתיין"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
def context46bp16 : List String := ["אמר", "רבה", "מנא", "אמינא", "לה", "דתנן", "א\"ר", "יהודה", "העיד", "בן", "בוכרי", "ביבנה", "כל", "כהן", "ששוקל", "אינו", "חוטא"]
def context46bp17 : List String := ["אמר", "לו", "רבן", "יוחנן", "בן", "זכאי", "לא", "כי", "אלא", "כל", "כהן", "שאינו", "שוקל", "חוטא", "אלא", "שהכהנים", "דורשין", "מקרא", "זה", "לעצמן"]
def context46bp21 : List String := ["אמר", "ליה", "אביי", "לעולם", "בבאות", "עם", "הזבח", "ודקא", "קשיא", "לך", "מתודה", "ולחמה", "לחמי", "תודה", "לא", "איקרו", "מנחה", "שתי", "הלחם", "איקרו", "מנחה", "שנא'", "(במדבר", "כח,", "כו)", "בהקריבכם", "מנחה", "חדשה", "לה'"]
def objection (accompanied namedMeal nameMatters : Bool) :=
  !accompanied || (nameMatters && namedMeal)
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context46bp16.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((context46bp17.drop 2).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  if p = «abaye» then decide ((context46bp21.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (accompanied : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 3).take 7 = ["וכל", "מנחת", "כהן", "כליל", "תהיה", "לא", "תאכל"] ∧
     (words.drop 12).take 8 = ["ושתי", "הלחם", "ולחם", "הפנים", "שלנו", "הן", "היאך", "נאכלין"] ∧
     (words.drop 26).take 12 = ["בבאות", "עם", "הזבח", "אטו", "תודה", "ולחמה", "מי", "לא", "מנדבי", "כהנים", "ואכלי", "להו"]) ∧
    (((context46bp17.drop 15).take 5 = ["שהכהנים", "דורשין", "מקרא", "זה", "לעצמן"]) ∧ (objection accompanied true false = true ↔ accompanied = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases accompanied <;> decide

theorem consequence (byName : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 40).take 10 = ["בבאות", "בפני", "עצמן", "וקתני", "היאך", "הן", "נאכלין", "אלמא", "לאכילה", "אתיין"]) ∧
    (((context46bp21.drop 12).take 9 = ["לחמי", "תודה", "לא", "איקרו", "מנחה", "שתי", "הלחם", "איקרו", "מנחה"]) ∧ ((objection true true byName = true ↔ byName = true) ∧ objection true false byName = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases byName <;> decide

end Talmud.CanTheLoavesBeEatenAlone
