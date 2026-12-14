import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34b:7–8. Arm to head raises the sanctity, so it is allowed whether or not they were worn; the first flag marks phylacteries of the head being converted, the second that they were worn. The prohibition applies to old phylacteries already worn; new ones may be converted. -/
namespace Talmud.ArmToHeadPhylacteries
open Catalog

def paragraph7 : List String := ["איני", "והא", "שלח", "רב", "חנניה", "משמיה", "דר'", "יוחנן", "תפלה", "של", "יד", "עושין", "אותה", "של", "ראש", "ושל", "ראש", "אין", "עושין", "אותה", "של", "יד", "לפי", "שאין", "מורידין", "מקדושה", "חמור'", "לקדושה", "קלה"]
def paragraph8 : List String := ["ל\"ק", "הא", "בעתיקתא", "הא", "בחדתתא", "ולמ\"ד", "הזמנה", "מילתא", "היא", "דאתני", "עלייהו", "מעיקרא"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayConvert (fromHead worn : Bool) := !fromHead || !worn

def inPassage (p : Person) : Bool :=
  if p = «rav-hananya» then decide ((words.drop 3).take 3 = ["רב", "חנניה", "משמיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 4 = ["יוחנן", "תפלה", "של", "יד"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-hananya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 7 = ["תפלה", "של", "יד", "עושין", "אותה", "של", "ראש"]) ∧
    (mayConvert false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-hananya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 4 = ["הא", "בעתיקתא", "הא", "בחדתתא"]) ∧
    (mayConvert true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ArmToHeadPhylacteries
