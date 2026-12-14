import VerifiedTalmud.Catalog
/-! 15b:21–22. The verse sets the grave beside the womb, which takes in and gives out. Rabbi Yoshiya, whom Rabbi Tavi cites, is not linked. The womb receives in silence and yet gives out loudly; what is received loudly gives out loudly all the more. -/
namespace Talmud.GraveAndWomb
open Catalog

def paragraph21 : List String := ["וא\"ר", "טבי", "א\"ר", "יאשיה", "מאי", "דכתיב", "(משלי", "ל,", "טו)", "שלש", "הנה", "לא", "תשבענה", "שאול", "ועוצר", "רחם", "וכי", "מה", "ענין", "שאול", "אצל", "רחם", "אלא", "לומר", "לך", "מה", "רחם", "מכניס", "ומוציא", "אף", "שאול", "מכניס", "ומוציא"]
def paragraph22 : List String := ["והלא", "דברים", "ק\"ו", "ומה", "רחם", "שמכניסין", "בו", "בחשאי", "מוציאין", "ממנו", "בקולי", "קולות", "שאול", "שמכניסין", "בו", "בקולי", "קולות", "אינו", "דין", "שמוציאין", "ממנו", "בקולי", "קולות", "מכאן", "תשובה", "לאומרים", "אין", "תחיית", "המתים", "מן", "התורה:"]

def words : List String := paragraph21 ++ paragraph22
abbrev releases (takesIn likeTheWomb : Bool) := takesIn && likeTheWomb
abbrev exitsLoudly (isWomb entersLoudly : Bool) := isWomb || entersLoudly

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tebi» then decide ((words.drop 1).take 1 = ["טבי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rebbi-tebi» = true ∧
     (words.drop 25).take 8 = ["מה", "רחם", "מכניס", "ומוציא", "אף", "שאול", "מכניס", "ומוציא"]) ∧
    (releases true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (e w : Bool) :
    (inPassage «rebbi-tebi» = true ∧
     (words.drop 45).take 11 = ["שאול", "שמכניסין", "בו", "בקולי", "קולות", "אינו", "דין", "שמוציאין", "ממנו", "בקולי", "קולות"]) ∧
    (exitsLoudly true e = true ∧ exitsLoudly w true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.GraveAndWomb
