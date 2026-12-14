import VerifiedTalmud.Catalog
/-! 18b:5–7. The first flag says the man walked behind his wife, the second that “after his wife” is read literally. Rav Naḥman reads it literally, and walking behind a woman marks an ignoramus. He objects that Elkanah and Elisha are also said to walk “after” a woman, so “after” must mean following her words and advice; read so, no verse shows ignorance. -/
namespace Talmud.ManoahWalkedAfterHisWife
open Catalog

def paragraph5 : List String := ["אמר", "רב", "נחמן", "מנוח", "עם", "הארץ", "היה", "שנאמר", "(שופטים", "יג,", "יא)", "ויקם", "וילך", "מנוח", "אחרי", "אשתו"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "נחמן", "בר", "יצחק", "אלא", "מעתה", "גבי", "אלקנה", "דכתיב", "וילך", "אלקנה", "אחרי", "אשתו", "הכי", "נמי", "וגבי", "אלישע", "דכתיב", "(מלכים", "ב", "ד,", "ל)", "ויקם", "וילך", "אחריה", "הכי", "נמי"]
def paragraph7 : List String := ["אלא", "אחרי", "דבריה", "ועצתה", "הכא", "נמי", "אחרי", "דבריה", "ועצתה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev ignorant (walkedBehind literal : Bool) : Bool := walkedBehind && literal

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 3 = ["רב", "נחמן", "מנוח"]) else
  if p = «manoah» then decide ((words.drop 3).take 3 = ["מנוח", "עם", "הארץ"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 18).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «elkanah» then decide ((words.drop 27).take 2 = ["וילך", "אלקנה"]) else
  if p = «elisha» then decide ((words.drop 33).take 2 = ["וגבי", "אלישע"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «manoah» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «elkanah» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 11).take 5 = ["ויקם", "וילך", "מנוח", "אחרי", "אשתו"]) ∧
    (ignorant true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «manoah» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «elkanah» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 45).take 4 = ["אלא", "אחרי", "דבריה", "ועצתה"]) ∧
    (ignorant w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ManoahWalkedAfterHisWife
