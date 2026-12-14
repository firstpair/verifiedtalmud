import VerifiedTalmud.Catalog
/-! 28b:7–8. The cases are a besieged city, a ship in distress and a man led to trial. An Israelite’s daughter married to a priest eats while he lives. A priest’s daughter married to an Israelite eats once he has died. Under doubt both possibilities must permit. -/
namespace Talmud.PresumedAliveOrDoubt
open Catalog

def paragraph7 : List String := ["מתני׳", "שלשה", "דברים", "אמר", "רבי", "אלעזר", "בן", "פרטא", "לפני", "חכמים", "וקיימו", "את", "דבריו", "על", "עיר", "שהקיפה", "כרקום", "ועל", "הספינה", "המוטרפת", "בים", "ועל", "היוצא", "לידון", "שהן", "בחזקת", "קיימין"]
def paragraph8 : List String := ["אבל", "עיר", "שכבשה", "כרקום", "וספינה", "שאבדה", "בים", "והיוצא", "ליהרג", "נותנין", "עליהן", "חומרי", "חיים", "וחומרי", "מתים", "בת", "ישראל", "לכהן", "ובת", "כהן", "לישראל", "לא", "תאכל", "בתרומה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev eats (priestBorn husbandAlive : Bool) := priestBorn != husbandAlive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-parta» then decide ((words.drop 5).take 3 = ["אלעזר", "בן", "פרטא"]) else
  false

theorem textualCase (c s j : Nat) :
    (inPassage «rabbi-elazar-b-parta» = true ∧
     (words.drop 13).take 11 = ["על", "עיר", "שהקיפה", "כרקום", "ועל", "הספינה", "המוטרפת", "בים", "ועל", "היוצא", "לידון"]) ∧
    (c = 1 → s = 1 → j = 1 → c + s + j = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-parta» = true ∧
     (words.drop 36).take 6 = ["נותנין", "עליהן", "חומרי", "חיים", "וחומרי", "מתים"]) ∧
    ((eats b true && eats b false) = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PresumedAliveOrDoubt
