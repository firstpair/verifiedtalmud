import VerifiedTalmud.Catalog
/-! 11a:11–12. If she could protest her conversion on reaching majority, would we pay her a fine that she might consume as a gentile? The answer: she collects only after majority, if she has not protested. The first flag says she has reached majority, the second that she protested. Once she has been an adult for one hour without protesting, she can no longer protest. The model counts the hours since majority. -/
namespace Talmud.ConvertMinorFineAfterMajority
open Catalog

def paragraph11 : List String := ["מתיב", "רבא", "אלו", "נערות", "שיש", "להן", "קנס", "הבא", "על", "הממזרת", "ועל", "הנתינה", "ועל", "הכותית", "ועל", "הגיורת", "ועל", "השבויה", "ועל", "השפחה", "שנפדו", "ושנתגיירו", "ושנשתחררו", "פחותות", "מבנות", "שלש", "שנים", "ויום", "אחד", "יש", "להן", "קנס", "ואי", "אמרת", "הגדילו", "יכולין", "למחות", "יהבינן", "לה", "קנס", "דאזלה", "ואכלה", "בגיותה"]
def paragraph12 : List String := ["לכי", "גדלה", "לכי", "גדלה", "נמי", "ממחייא", "ונפקא", "כיון", "שהגדילה", "שעה", "אחת", "ולא", "מיחתה", "שוב", "אינה", "יכולה", "למחות"]

def words : List String := paragraph11 ++ paragraph12
abbrev fineCollectible (grown protested : Bool) : Bool := grown && !protested
abbrev mayProtest (hoursGrown : Nat) (protestedFirstHour : Bool) : Bool := hoursGrown == 0 || protestedFirstHour

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["מתיב", "רבא"]) else
  false

theorem textualCase (p g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 37).take 6 = ["יהבינן", "לה", "קנס", "דאזלה", "ואכלה", "בגיותה"]) ∧
    (fineCollectible false p = false ∧ fineCollectible true false = true ∧ fineCollectible g true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

theorem consequence (h : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 50).take 10 = ["כיון", "שהגדילה", "שעה", "אחת", "ולא", "מיחתה", "שוב", "אינה", "יכולה", "למחות"]) ∧
    (mayProtest (h + 1) false = false ∧ mayProtest 0 false = true) := by
  refine ⟨by decide, ?_⟩
  simp [mayProtest]

end Talmud.ConvertMinorFineAfterMajority
