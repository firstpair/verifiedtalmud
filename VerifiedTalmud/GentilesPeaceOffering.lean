import VerifiedTalmud.Catalog
/-! 73b:3–4. The flags mark that it was given to a priest and that the eater is a priest. The first flag marks an offering brought by a gentile. The second marks one given so that a Jew is atoned by it. -/
namespace Talmud.GentilesPeaceOffering
open Catalog

def paragraph3 : List String := ["מתיב", "רב", "חמא", "בר", "גוריא", "עובד", "כוכבים", "שהתנדב", "להביא", "שלמים", "נתנן", "לישראל", "ישראל", "אוכלן", "נתנן", "לכהן", "הכהן", "אוכלן"]
def paragraph4 : List String := ["אמר", "רבא", "הכי", "קא", "אמר", "על", "מנת", "שיתכפר", "בהן", "ישראל", "ישראל", "אוכלן", "על", "מנת", "שיתכפר", "בהן", "כהן", "כהן", "אוכלן"]

def words : List String := paragraph3 ++ paragraph4
abbrev eats (givenToPriest eaterIsPriest : Bool) := givenToPriest == eaterIsPriest
abbrev eatenAtAll (gentileBrought forAtonementOfJew : Bool) := !gentileBrought || forAtonementOfJew

def inPassage (p : Person) : Bool :=
  if p = «rav-hama-b-gurya» then decide ((words.drop 0).take 5 = ["מתיב", "רב", "חמא", "בר", "גוריא"]) else
  if p = «rava» then decide ((words.drop 18).take 5 = ["אמר", "רבא", "הכי", "קא", "אמר"]) else
  false

theorem textualCase (g e : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 8 = ["נתנן", "לישראל", "ישראל", "אוכלן", "נתנן", "לכהן", "הכהן", "אוכלן"]) ∧
    (eats g e = true ↔ g = e) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 7 = ["על", "מנת", "שיתכפר", "בהן", "ישראל", "ישראל", "אוכלן"]) ∧
    (eatenAtAll false a = true ∧ (eatenAtAll true a = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GentilesPeaceOffering
