import VerifiedTalmud.Catalog
/-! 49a:4–5. With the other three conditions met, liability to stoning turns on her still being in her father’s house, not handed to the husband’s agents. Code 2 is strangulation. Rav Naḥman bar Yitzḥak cites this mishna for the same principle. -/
namespace Talmud.InHerFathersHouse
open Catalog

def paragraph4 : List String := ["אמר", "רב", "פפא", "אף", "אנן", "נמי", "תנינא", "הבא", "על", "נערה", "המאורסה", "אינו", "חייב", "עד", "שתהא", "נערה", "בתולה", "מאורסה", "והיא", "בבית", "אביה", "בשלמא", "נערה", "ולא", "בוגרת", "בתולה", "ולא", "בעולה", "מאורסה", "ולא", "נשואה", "בבית", "אביה", "למעוטי", "מאי", "לאו", "למעוטי", "מסר", "האב", "לשלוחי", "הבעל"]
def paragraph5 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אף", "אנן", "נמי", "תנינא", "הבא", "על", "אשת", "איש", "כיון", "שנכנסה", "לרשות", "הבעל", "לנשואין", "אף", "על", "פי", "שלא", "נבעלה", "הבא", "עליה", "הרי", "זה", "בחנק", "נכנסה", "לרשות", "הבעל", "בעלמא", "שמע", "מינה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev stoning (young virgin betrothed inFathersHouse : Bool) := young && virgin && betrothed && inFathersHouse
abbrev penalty (enteredHusbandsDomain consummated : Bool) : Nat := if enteredHusbandsDomain then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 42).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 13).take 8 = ["עד", "שתהא", "נערה", "בתולה", "מאורסה", "והיא", "בבית", "אביה"]) ∧
    (stoning true true true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 54).take 10 = ["כיון", "שנכנסה", "לרשות", "הבעל", "לנשואין", "אף", "על", "פי", "שלא", "נבעלה"]) ∧
    (penalty true c = 2) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.InHerFathersHouse
