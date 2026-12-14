import VerifiedTalmud.Catalog
/-! 14b:15–19. The first flag marks paired items, the second intent of half an olive-bulk from each. Abaye: with paired items the Rabbis decree one because of its fellow; but where the intent is half and half, there is nothing to decree. The first flag marks improper intent at the handful, the second that the handful is the only permitting act. In the sinner’s and the jealousy meal offering it is, so the offering is piggul and carries karet. -/
namespace Talmud.PiggulByTheHandful
open Catalog

def paragraph15 : List String := ["כבשים", "נמי", "כבש", "אטו", "כבש", "חבירו"]
def paragraph16 : List String := ["בזך", "אטו", "בזך", "חבירו"]
def paragraph17 : List String := ["אלא", "הכא", "מי", "איכא", "חצי", "מתיר", "וחצי", "אכילה", "בעלמא", "דליקום", "וליגזר"]
def paragraph18 : List String := ["הכי", "נמי", "מסתברא", "דטעמא", "דרבנן", "מש\"ה", "הוא", "דקתני", "סיפא", "מודים", "חכמים", "לר\"מ", "במנחת", "חוטא", "ומנחת", "קנאות", "שאם", "פיגל", "בקומץ", "שפיגול", "וחייבין", "עליה", "כרת", "שהקומץ", "הוא", "המתיר"]
def paragraph19 : List String := ["הא", "למה", "לי", "למיתנא", "כלל", "פשיטא", "מי", "איכא", "מתיר", "אחרינא", "אלא", "לאו", "הא", "קמ\"ל", "דטעמא", "דקומץ", "משום", "דאיכא", "קומץ", "דמנחת", "חוטא", "דדמי", "ליה:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev rabbisDisqualify (pairedItems halfEach : Bool) := pairedItems && !halfEach
abbrev piggul (intentAtHandful singlePermitter : Bool) := intentAtHandful && singlePermitter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 32).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 4 = ["בזך", "אטו", "בזך", "חבירו"]) ∧
    (rabbisDisqualify true false = true ∧ rabbisDisqualify p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 7 = ["מודים", "חכמים", "לר\"מ", "במנחת", "חוטא", "ומנחת", "קנאות"]) ∧
    (piggul true true = true ∧ piggul false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PiggulByTheHandful
