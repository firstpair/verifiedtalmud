import VerifiedTalmud.Catalog
/-! 2b:5–11. Hold seven days of preparation fixed. Test unscheduled offerings, the festivals collectively and one seven-day festival against the inauguration pattern. Rav Mesharshiyya requires a match even in preceding sanctity. Prior sacred days exclude the Eighth Day despite the proposed a fortiori argument. -/
namespace Talmud.MesharshiyyaAndThePrecedingDay
open Catalog

def paragraph5 : List String := ["לכפר", "אלו", "מעשה", "יום", "הכפורים", "ואימא", "כפרה", "דקרבנות"]
def paragraph6 : List String := ["מי", "ידעינן", "הי", "כהן", "מתרמי", "דבעי", "ליה", "פרישה", "אמרי", "אלמה", "לא", "ניבעי", "ליה", "פרישה", "לכוליה", "משמרת", "בית", "אב", "דנין", "דבר", "שקבוע", "לו", "זמן", "מדבר", "שקבוע", "לו", "זמן", "לאפוקי", "קרבנות", "דכל", "יומא", "איתנהו"]
def paragraph7 : List String := ["ואימא", "רגלים", "דנין", "דבר", "שנוהג", "פעם", "אחת", "בשנה", "מדבר", "הנוהג", "פעם", "אחת", "בשנה", "לאפוקי", "רגלים", "דלאו", "פעם", "אחת", "בשנה", "נינהו"]
def paragraph8 : List String := ["ואימא", "רגל", "אחד", "וכי", "תימא", "לא", "ידעינן", "הי", "מינייהו", "אי", "חג", "המצות", "הואיל", "ופתח", "בו", "הכתוב", "תחלה", "אי", "חג", "הסוכות", "הואיל", "ומרובה", "מצותו"]
def paragraph9 : List String := ["אלא", "דנין", "פרישת", "שבעה", "ליום", "אחד", "מפרישת", "שבעה", "ליום", "אחד", "ואין", "דנין", "פרישת", "שבעה", "לשבעה", "מפרישת", "שבעה", "ליום", "אחד"]
def paragraph10 : List String := ["ואימא", "שמיני", "דפרישת", "שבעה", "ליום", "אחד", "הוא", "דנין", "דבר", "שאין", "קדושה", "לפניו", "מדבר", "שאין", "קדושה", "לפניו", "ואין", "דנין", "דבר", "שיש", "קדושה", "לפניו", "מדבר", "שאין", "קדושה", "לפניו"]
def paragraph11 : List String := ["ולאו", "קל", "וחומר", "הוא", "השתא", "דבר", "שאין", "קדושה", "לפניו", "בעי", "פרישה", "דבר", "שיש", "קדושה", "לפניו", "לא", "כל", "שכן", "אמר", "רב", "משרשיא", "לא", "הזה", "כתיב", "כזה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev matchesDay (fixed : Bool) (annual days : Nat) (prior : Bool) := fixed = true ∧ annual = 1 ∧ days = 1 ∧ prior = false

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 147).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 26).take 9 = ["דנין", "דבר", "שקבוע", "לו", "זמן", "מדבר", "שקבוע", "לו", "זמן"] ∧
     (words.drop 45).take 3 = ["פעם", "אחת", "בשנה"] ∧
     (words.drop 93).take 9 = ["ואין", "דנין", "פרישת", "שבעה", "לשבעה", "מפרישת", "שבעה", "ליום", "אחד"]) ∧
    (¬ matchesDay false 1 1 false ∧ ¬ matchesDay true 3 1 false ∧ ¬ matchesDay true 1 7 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 102).take 2 = ["ואימא", "שמיני"] ∧
     (words.drop 120).take 4 = ["דבר", "שיש", "קדושה", "לפניו"] ∧
     (words.drop 146).take 7 = ["אמר", "רב", "משרשיא", "לא", "הזה", "כתיב", "כזה"]) ∧
    (matchesDay true 1 1 p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MesharshiyyaAndThePrecedingDay
