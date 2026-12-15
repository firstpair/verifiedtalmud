import VerifiedTalmud.Catalog
/-! 16a:8–9. Four hundred: four hundreds of one shofar each. From Ezra: whoever did not come within three days when summoned forfeited his property. -/
namespace Talmud.BarakFourHundredShofarotAndThreeDays
open Catalog

def paragraph8 : List String := ["ואמר", "עולא", "בד'", "מאה", "שיפורי", "שמתיה", "ברק", "למרוז", "איכא", "דאמרי", "גברא", "רבה", "הוה", "ואיכא", "דאמרי", "כוכבא", "הוה", "שנאמר", "(שופטים", "ה,", "כ)", "מן", "שמים", "נלחמו", "הכוכבים"]
def paragraph9 : List String := ["ומנלן", "דמפקרינן", "נכסיה", "דכתיב", "(עזרא", "י,", "ח)", "וכל", "אשר", "לא", "יבא", "לשלשת", "הימים", "בעצת", "השרים", "והזקנים", "יחרם", "כל", "רכושו", "והוא", "יבדל", "מקהל", "הגולה"]

def words : List String := paragraph8 ++ paragraph9
abbrev shofarot (hundreds each : Nat) : Nat := hundreds * each
abbrev forfeits (daysAbsent : Nat) (summoned : Bool) : Bool := summoned && daysAbsent ≥ 3

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["ואמר", "עולא"]) else
  if p = «barak» then decide ((words.drop 6).take 1 = ["ברק"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «barak» = true ∧
     (words.drop 2).take 6 = ["בד'", "מאה", "שיפורי", "שמתיה", "ברק", "למרוז"]) ∧
    (shofarot 4 100 = 400) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «barak» = true ∧
     (words.drop 32).take 6 = ["וכל", "אשר", "לא", "יבא", "לשלשת", "הימים"]) ∧
    (forfeits 3 true = true ∧ forfeits 2 true = false ∧ forfeits 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarakFourHundredShofarotAndThreeDays
