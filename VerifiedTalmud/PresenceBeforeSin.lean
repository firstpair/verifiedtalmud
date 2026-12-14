import VerifiedTalmud.Catalog
/-! 3b:11–12. The flag marks that the fault lies with the wife. The saying disclaims concern in the case of the husband. The flag marks that Israel had sinned. -/
namespace Talmud.PresenceBeforeSin
open Catalog

def paragraph11 : List String := ["א\"ר", "חסדא", "זנותא", "בביתא", "כי", "קריא", "לשומשמא", "וא\"ר", "חסדא", "תוקפא", "בביתא", "כי", "קריא", "לשומשמא", "אידי", "ואידי", "באיתתא", "אבל", "בגברא", "לית", "לן", "בה"]
def paragraph12 : List String := ["ואמר", "רב", "חסדא", "בתחילה", "קודם", "שחטאו", "ישראל", "היתה", "שכינה", "שורה", "עם", "כל", "אחד", "ואחד", "שנאמר", "(דברים", "כג,", "טו)", "כי", "ה'", "אלהיך", "מתהלך", "בקרב", "מחניך", "כיון", "שחטאו", "נסתלקה", "שכינה", "מהם", "שנאמר", "(דברים", "כג,", "טו)", "ולא", "יראה", "בך", "ערות", "דבר", "ושב", "מאחריך"]

def words : List String := paragraph11 ++ paragraph12
abbrev harmsHouse (inWife : Bool) := inWife
abbrev dwells (sinned : Bool) := !sinned

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 23).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 14).take 8 = ["אידי", "ואידי", "באיתתא", "אבל", "בגברא", "לית", "לן", "בה"]) ∧
    (harmsHouse w = false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 46).take 5 = ["כיון", "שחטאו", "נסתלקה", "שכינה", "מהם"]) ∧
    (dwells s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PresenceBeforeSin
