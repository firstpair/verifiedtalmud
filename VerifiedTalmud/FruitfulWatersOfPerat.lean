import VerifiedTalmud.Catalog
/-! 55b:3–4. Rav Naḥman bar Yitzḥak, or some say Rav Aḥa bar Ya’akov: it is the Euphrates named at the beginning, the river that went out of Eden. The flags mark identification with the Euphrates and with the river of the beginning. Rabbi Meir: its name is Yuval, and it is called Perat because its waters are fruitful and multiply. The flags mark the two descriptions. -/
namespace Talmud.FruitfulWatersOfPerat
open Catalog

def paragraph3 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "ואיתימא", "רב", "אחא", "בר", "יעקב", "הוא", "פרת", "דמעיקרא"]
def paragraph4 : List String := ["תניא", "רבי", "מאיר", "אומר", "יובל", "שמו", "שנאמר", "(ירמיה", "יז,", "ח)", "והיה", "כעץ", "שתול", "על", "מים", "ועל", "יובל", "ישלח", "שרשיו", "ולמה", "נקרא", "שמו", "פרת", "שמימיו", "פרים", "ורבים"]

def words : List String := paragraph3 ++ paragraph4
abbrev fourthRiver (isPerat fromBeginning : Bool) := isPerat && fromBeginning
abbrev peratName (fruitful multiplies : Bool) := fruitful && multiplies

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 5).take 5 = ["ואיתימא", "רב", "אחא", "בר", "יעקב"]) else
  if p = «rabbi-meir» then decide ((words.drop 14).take 3 = ["רבי", "מאיר", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 3 = ["הוא", "פרת", "דמעיקרא"]) ∧
    (fourthRiver true b = b ∧ fourthRiver false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f m : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 36).take 3 = ["שמימיו", "פרים", "ורבים"]) ∧
    (peratName f m = true ↔ f = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.FruitfulWatersOfPerat
