import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:5–6, 27b:9, 27b:10. The contrast can concern lineage alone. With lineage fixed as eligible, a monetary witness defect accepted only in that forum would separate eligibility for the two forums without changing the lineage comparison. This is the proposed reading under Rabbi Yosei against inferring Rabbi Meir. After Rav Pappi’s argument Bar Ḥama undertakes his tax for all his years. With a positive constant annual amount and two modeled years, paying only the first leaves one entire installment. For a listed head of a family, use the last flag for moving from him to his son or son-in-law. Compare the ordinary extension with the special wording for the stepson alone. -/
namespace Talmud.TheScopeOfTheAnonymousRule
open Catalog

def paragraph5 : List String := ["ממאי", "דילמא", "בפסולי", "יוחסין", "קאי"]
def paragraph6 : List String := ["דאי", "לא", "תימא", "הכי", "סיפא", "דקתני", "יש", "ראוי", "לדון", "דיני", "ממונות", "ואין", "ראוי", "לדון", "דיני", "נפשות", "אמאי", "אינו", "ראוי", "דאיתזם", "בדיני", "נפשות", "ראוי", "לדון", "דיני", "ממונות", "והא", "דברי", "הכל", "פסול", "הוא", "אלא", "בפסול", "יוחסין", "קאי", "ה\"נ", "בפסול", "יוחסין", "קאי"]
def paragraph9 : List String := ["קם", "בר", "חמא", "נשקיה", "אכרעיה", "וקבליה", "לכרגיה", "דכולי", "שניה:"]
def paragraph10 : List String := ["מתני׳", "ואלו", "הן", "הקרובין", "אחיו", "ואחי", "אביו", "ואחי", "אמו", "ובעל", "אחותו", "ובעל", "אחות", "אביו", "ובעל", "אחות", "אמו", "ובעל", "אמו", "וחמיו", "וגיסו", "הן", "ובניהן", "וחתניהן", "וחורגו", "לבדו"]
def context27bp3 : List String := ["אמר", "ליה", "רב", "פפי", "הני", "מילי", "היכא", "דלא", "סתם", "לן", "תנא", "כרבי", "מאיר", "הכא", "סתם", "לן", "תנא", "כרבי", "מאיר"]
def context27bp4 : List String := ["ממאי", "אילימא", "מהא", "דתנן", "כל", "הראוי", "לדון", "דיני", "נפשות", "ראוי", "לדון", "דיני", "ממונות", "מני", "אילימא", "רבי", "יוסי", "היא", "הא", "איכא", "עד", "זומם", "דממון", "דכשר", "לדיני", "נפשות", "ופסול", "לדיני", "ממונות", "אלא", "לאו", "רבי", "מאיר", "היא"]
def context27bp8 : List String := ["מני", "אילימא", "רבי", "יוסי", "והאיכא", "עדות", "בדיני", "נפשות", "שאין", "האשה", "כשרה", "לה", "והן", "כשרין", "לה", "אלא", "לאו", "רבי", "מאיר", "היא"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph9 ++ paragraph10

def eligible (lineage oath : Bool) := lineage && oath
def barredKin (listed stepson descendant : Bool) :=
  listed && (!stepson || !descendant)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((context27bp3.drop 2).take 2 = ["רב", "פפי"]) else
  if p = «rabbi-meir» then decide ((context27bp3.drop 11).take 2 = ["כרבי", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context27bp4.drop 15).take 2 = ["רבי", "יוסי"]) else
  if p = «bar-hama-sanhedrin» then decide ((words.drop 45).take 2 = ["בר", "חמא"]) else
  false

theorem narrowReading (c m : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (context27bp4.drop 4).take 9 = ["כל", "הראוי", "לדון", "דיני", "נפשות", "ראוי", "לדון", "דיני", "ממונות"] ∧
     (words.drop 1).take 4 = ["דילמא", "בפסולי", "יוחסין", "קאי"] ∧
     (words.drop 27).take 9 = ["ראוי", "לדון", "דיני", "ממונות", "והא", "דברי", "הכל", "פסול", "הוא"]) ∧
    (eligible true c ≠ eligible true m ↔ c ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem personalUndertaking (tax : Nat) :
    (inPassage «bar-hama-sanhedrin» = true ∧
     inPassage «rav-pappi» = true ∧
     (context27bp8.drop 15).take 5 = ["אלא", "לאו", "רבי", "מאיר", "היא"] ∧
     (words.drop 44).take 9 = ["קם", "בר", "חמא", "נשקיה", "אכרעיה", "וקבליה", "לכרגיה", "דכולי", "שניה:"]) ∧
    (0 < tax → 2*tax - tax = tax ∧ tax < 2*tax) := by
  refine ⟨by decide, ?_⟩
  omega

theorem stepson (l d : Bool) :
    ((words.drop 74).take 5 = ["הן", "ובניהן", "וחתניהן", "וחורגו", "לבדו"]) ∧
    (barredKin l false d ≠ barredKin l true d ↔ l = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

end Talmud.TheScopeOfTheAnonymousRule
