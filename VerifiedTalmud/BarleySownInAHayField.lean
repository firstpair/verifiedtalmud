import VerifiedTalmud.Catalog
/-! 106b:11–13. In the mishna the land failed its owner’s purpose; flags: the crop was blighted, the land did its owner’s mission. Rav Ḥaviva of Sura of the Euphrates asked Ravina; Ravina answers that the land produced the hay it was leased for, so blighted barley is no payment. -/
namespace Talmud.BarleySownInAHayField
open Catalog

def paragraph11 : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "בעשרה", "כור", "חטים", "לשנה", "ולקתה", "נותן", "לו", "מתוכה", "היו", "חטיה", "יפות", "לא", "יאמר", "לו", "הריני", "לוקח", "מן", "השוק", "אלא", "נותן", "לו", "מתוכה:"]
def paragraph12 : List String := ["גמ׳", "ההוא", "גברא", "דקביל", "ארעא", "לאספסתא", "בכורי", "דשערי", "עבדא", "אספסתא", "וחרשה", "וזרעה", "שערי", "ולקו", "הני", "שערי", "שלחה", "רב", "חביבא", "מסורא", "דפרת", "לקמיה", "דרבינא", "כי", "האי", "גונא", "מאי", "כי", "לקתה", "נותן", "לו", "מתוכה", "דמי", "או", "לא"]
def paragraph13 : List String := ["אמר", "ליה", "מי", "דמי", "התם", "לא", "עבדא", "ארעא", "שליחותא", "דמרה", "הכא", "עבדא", "ארעא", "שליחותא", "דמרה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev payFromField (p : Person) (blighted landDidMission : Bool) : Bool := if p = «ravina-(i)» then blighted && !landDidMission else blighted

def inPassage (p : Person) : Bool :=
  if p = «rav-haviva-from-sura» then decide ((words.drop 43).take 3 = ["רב", "חביבא", "מסורא"]) else
  if p = «ravina-(i)» then decide ((words.drop 48).take 1 = ["דרבינא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-haviva-from-sura» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 8).take 4 = ["ולקתה", "נותן", "לו", "מתוכה"]) ∧
    (payFromField «ravina-(i)» a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-haviva-from-sura» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 71).take 5 = ["הכא", "עבדא", "ארעא", "שליחותא", "דמרה"]) ∧
    (payFromField «ravina-(i)» true true = false ∧ payFromField «rav-haviva-from-sura» true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarleySownInAHayField
