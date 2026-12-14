import VerifiedTalmud.Catalog
/-! 10a:23–24. The flags mark that the maker is God and that he made the work. Flesh and blood is outlasted by his works; God outlasts His. The flags mark the Holy One and the soul. He said them corresponding to both. -/
namespace Talmud.NoneCanOutlastYou
open Catalog

def paragraph23 : List String := ["מאי", "כי", "אין", "בלתך", "אמר", "ר'", "יהודה", "בר", "מנסיא", "אל", "תקרי", "כי", "אין", "בלתך", "אלא", "אין", "לבלותך", "שלא", "כמדת", "הקדוש", "ברוך", "הוא", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "מעשה", "ידיו", "מבלין", "אותו", "והקב\"ה", "מבלה", "מעשיו"]
def paragraph24 : List String := ["א\"ל", "אנא", "הכי", "קא", "אמינא", "לך", "הני", "חמשה", "ברכי", "נפשי", "כנגד", "מי", "אמרן", "דוד", "לא", "אמרן", "אלא", "כנגד", "הקב\"ה", "וכנגד", "נשמה"]

def words : List String := paragraph23 ++ paragraph24
abbrev creatorOutlastsWork (divine madeIt : Bool) : Bool := divine && madeIt
abbrev againstBoth (god soul : Bool) : Bool := god && soul

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 45).take 4 = ["כנגד", "מי", "אמרן", "דוד"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 32).take 3 = ["והקב\"ה", "מבלה", "מעשיו"]) ∧
    (creatorOutlastsWork true true = true ∧ creatorOutlastsWork false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (g : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 49).take 7 = ["לא", "אמרן", "אלא", "כנגד", "הקב\"ה", "וכנגד", "נשמה"]) ∧
    (againstBoth true true = true ∧ againstBoth g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.NoneCanOutlastYou
