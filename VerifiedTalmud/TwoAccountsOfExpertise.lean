import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3b:13–15. The reply to Rabba bar Ulla denies that ordinary food kept in sacred purity acquires the sacred classification. That removes this particular independent rationale for mentioning impurity in the ordinary case. The replies to Ravina presume expertise among usual practitioners and discount concern about fainting. In each test, allowing the relevant presumption matters only when direct assurance is missing. -/
namespace Talmud.TwoAccountsOfExpertise
open Catalog

def paragraph13 : List String := ["להך", "לישנא", "דאמרת", "התם", "עיקר", "והכא", "איידי", "דתנא", "טמא", "בחולין", "תנא", "נמי", "טמא", "במוקדשין", "טמא", "בחולין", "גופיה", "לא", "איצטריכא", "ליה", "חולין", "שנעשו", "על", "טהרת", "קדש", "לאו", "כקדש", "דמו"]
def paragraph14 : List String := ["כולהו", "כרבינא", "לא", "אמרי", "להך", "לישנא", "דאמר", "מומחין", "אין", "שאין", "מומחין", "לא", "רוב", "מצויין", "אצל", "שחיטה", "מומחין", "הן"]
def paragraph15 : List String := ["להך", "לישנא", "דאמר", "מוחזקין", "אין", "שאין", "מוחזקין", "לא", "לעלופי", "לא", "חיישינן"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
def context3bp12 : List String := ["כולהו", "כרבה", "בר", "עולא", "לא", "אמרי", "להך", "לישנא", "דאמרת", "הכא", "עיקר", "אדרבה", "התם", "עיקר", "דבקדשים", "קאי"]
def context3bp14 : List String := ["כולהו", "כרבינא", "לא", "אמרי", "להך", "לישנא", "דאמר", "מומחין", "אין", "שאין", "מומחין", "לא", "רוב", "מצויין", "אצל", "שחיטה", "מומחין", "הן"]
def independentNeed (treatedAsSacred repeated : Bool) := treatedAsSacred && !repeated
def cleared (known presumption : Bool) := known || presumption
def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-ulla» then decide ((context3bp12.drop 1).take 3 = ["כרבה", "בר", "עולא"]) else
  if p = «ravina-(i)» then decide ((context3bp14.drop 1).take 1 = ["כרבינא"]) else
  false

theorem textualCase (repeated status : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 3).take 7 = ["התם", "עיקר", "והכא", "איידי", "דתנא", "טמא", "בחולין"] ∧
     (words.drop 14).take 6 = ["טמא", "בחולין", "גופיה", "לא", "איצטריכא", "ליה"] ∧
     (words.drop 20).take 8 = ["חולין", "שנעשו", "על", "טהרת", "קדש", "לאו", "כקדש", "דמו"]) ∧
    (((context3bp12.drop 0).take 6 = ["כולהו", "כרבה", "בר", "עולא", "לא", "אמרי"]) ∧ (independentNeed false repeated = false ∧ (independentNeed status false = true ↔ status = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases repeated <;> cases status <;> decide

theorem consequence (skill steadiness : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 28).take 4 = ["כולהו", "כרבינא", "לא", "אמרי"] ∧
     (words.drop 35).take 5 = ["מומחין", "אין", "שאין", "מומחין", "לא"] ∧
     (words.drop 40).take 6 = ["רוב", "מצויין", "אצל", "שחיטה", "מומחין", "הן"] ∧
     (words.drop 49).take 5 = ["מוחזקין", "אין", "שאין", "מוחזקין", "לא"] ∧
     (words.drop 54).take 3 = ["לעלופי", "לא", "חיישינן"]) ∧
    ((cleared skill true && cleared steadiness true) ≠ (cleared skill false && cleared steadiness false) ↔ skill = false ∨ steadiness = false) := by
  refine ⟨by decide, ?_⟩
  cases skill <;> cases steadiness <;> decide

end Talmud.TwoAccountsOfExpertise
