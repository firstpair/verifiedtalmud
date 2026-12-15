import VerifiedTalmud.Catalog
/-! 9a:2–4. The flags mark Ashurit script and writing on parchment in ink. The baraita requires both, so even Hebrew written in another script would be invalid, and singling out a translation would be pointless. The flags mark writing in Greek and writing a Torah scroll (rather than phylacteries or mezuzot). Rabban Shimon ben Gamliel of the Mishnah (written רשב״ג) allows Greek for scrolls; phylacteries and mezuzot must stay as written. -/
namespace Talmud.AbayeOnScriptAndGreekScrolls
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "אביי", "במאי", "אוקימתא", "לההיא", "בגופן", "שלהן", "מאי", "איריא", "מקרא", "שכתבו", "תרגום", "ותרגום", "שכתבו", "מקרא", "אפילו", "מקרא", "שכתבו", "מקרא", "ותרגום", "שכתבו", "תרגום", "נמי", "דהא", "קתני", "עד", "שיכתבנו", "אשורית", "על", "הספר", "בדיו"]
def paragraph3 : List String := ["אלא", "לא", "קשיא", "הא", "רבנן", "הא", "רשב\"ג"]
def paragraph4 : List String := ["אי", "רשב\"ג", "הא", "איכא", "יונית", "אלא", "לא", "קשיא", "כאן", "בספרים", "כאן", "בתפלין", "ומזוזות"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev validScroll (ashurit ink : Bool) := ashurit && ink
abbrev greekPermitted (greek torahScroll : Bool) := !greek || torahScroll

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 38).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (a i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 26).take 6 = ["עד", "שיכתבנו", "אשורית", "על", "הספר", "בדיו"]) ∧
    (validScroll true true = true ∧ validScroll false i = false ∧ validScroll a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 47).take 5 = ["כאן", "בספרים", "כאן", "בתפלין", "ומזוזות"]) ∧
    (greekPermitted true true = true ∧ greekPermitted true false = false ∧ greekPermitted false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AbayeOnScriptAndGreekScrolls
