import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 135a:13–14. A true flag marks the view that items consecrated for Temple upkeep are included in that requirement. Rabbi Mani bar Patish in Rabbi Yannai’s name sets a case where the fleece itself was excluded from the consecration. The verse still exempts the sheep. -/
namespace Talmud.FleeceOfConsecratedSheep
open Catalog

def paragraph13 : List String := ["והא", "בעי", "העמדה", "והערכה", "הניחא", "למאן", "דאמר", "קדשי", "בדק", "הבית", "לא", "היו", "בכלל", "העמדה", "והערכה", "אלא", "למ\"ד", "היו", "מאי", "איכא", "למימר"]
def paragraph14 : List String := ["אמר", "ר'", "מני", "בר", "פטיש", "משום", "ר'", "ינאי", "הכא", "במקדיש", "בהמתו", "לבדק", "הבית", "חוץ", "מגיזותיה", "סד\"א", "ליגזוז", "וליתיב", "ליה", "אמר", "קרא", "צאנך", "ולא", "צאן", "של", "הקדש"]

def words : List String := paragraph13 ++ paragraph14
abbrev appraised (included : Bool) := included
abbrev owesFleece (consecrated : Bool) := !consecrated

def inPassage (p : Person) : Bool :=
  if p = «rav-mani-b-patish» then decide ((words.drop 23).take 3 = ["מני", "בר", "פטיש"]) else
  if p = «rabbi-yannai» then decide ((words.drop 28).take 1 = ["ינאי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-mani-b-patish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 7).take 8 = ["קדשי", "בדק", "הבית", "לא", "היו", "בכלל", "העמדה", "והערכה"]) ∧
    (appraised i = false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-mani-b-patish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 30).take 6 = ["במקדיש", "בהמתו", "לבדק", "הבית", "חוץ", "מגיזותיה"] ∧
     (words.drop 42).take 5 = ["צאנך", "ולא", "צאן", "של", "הקדש"]) ∧
    (owesFleece c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FleeceOfConsecratedSheep
