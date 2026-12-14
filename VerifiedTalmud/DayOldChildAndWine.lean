import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 57a:5–7. The flag records knowledge of idolatry and its service. The baraita makes the wine forbidden only through those who understand. -/
namespace Talmud.DayOldChildAndWine
open Catalog

def paragraph5 : List String := ["גופא", "אמר", "רב", "תינוק", "בן", "יומו", "עושה", "יין", "נסך"]
def paragraph6 : List String := ["איתיביה", "רב", "שימי", "בר", "חייא", "לרב", "הלוקח", "עבדים", "מן", "העובדי", "כוכבים", "שמלו", "ולא", "טבלו", "וכן", "בני", "השפחות", "שמלו", "ולא", "טבלו", "רוקן", "ומדרסן", "בשוק", "טמא", "ואמרי", "לה", "טהור"]
def paragraph7 : List String := ["יינן", "גדולים", "עושים", "יין", "נסך", "קטנים", "אין", "עושים", "יין", "נסך", "ואלו", "הן", "גדולים", "ואלו", "הן", "קטנים", "גדולים", "יודעין", "בטיב", "עבודת", "כוכבים", "ומשמשיה", "קטנים", "אינם", "יודעין", "בטיב", "עבודת", "כוכבים", "ומשמשיה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev ravRule (_knows : Bool) := true
abbrev baraitaRule (knows : Bool) := knows

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 3 = ["אמר", "רב", "תינוק"]) else
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 11).take 3 = ["שימי", "בר", "חייא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 3).take 6 = ["תינוק", "בן", "יומו", "עושה", "יין", "נסך"]) ∧
    (ravRule k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 37).take 9 = ["גדולים", "עושים", "יין", "נסך", "קטנים", "אין", "עושים", "יין", "נסך"] ∧
     (words.drop 58).take 7 = ["קטנים", "אינם", "יודעין", "בטיב", "עבודת", "כוכבים", "ומשמשיה"]) ∧
    (baraitaRule k ≠ ravRule k ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.DayOldChildAndWine
