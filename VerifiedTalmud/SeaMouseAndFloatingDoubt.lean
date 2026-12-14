import VerifiedTalmud.Catalog
/-! 127a:5–7. The flags mark that the sea is treated as a place of impurity and that “that creep” includes the sea mouse. Rava answers that once the sea is such a place, land and sea do not differ. The flags mark a floating source of impurity and a doubt in the private domain. “Upon the earth” excludes floating doubtful impurity, which stays pure. -/
namespace Talmud.SeaMouseAndFloatingDoubt
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "ההוא", "מדרבנן", "לרבא", "אימא", "בשרץ", "לאתויי", "עכבר", "שחציו", "בשר", "וחציו", "אדמה", "השורץ", "כל", "שהוא", "שורץ", "ואפילו", "עכבר", "שבים", "ואי", "משום", "על", "הארץ", "על", "הארץ", "יטמא", "ירד", "לים", "לא", "יטמא"]
def paragraph6 : List String := ["אמר", "ליה", "ומאחר", "דשויתיה", "לים", "מקום", "טומאה", "מה", "לי", "הכא", "מה", "לי", "הכא"]
def paragraph7 : List String := ["והאי", "על", "הארץ", "מיבעי", "ליה", "להוציא", "ספק", "טומאה", "צפה", "דא\"ר", "יצחק", "בר", "אבדימי", "על", "הארץ", "להוציא", "ספק", "טומאה", "צפה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev seaMouseImpure (seaIsImpurityPlace fromVerse : Bool) := seaIsImpurityPlace && fromVerse
abbrev doubtImpure (floating privateDomain : Bool) := privateDomain && !floating

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 54).take 3 = ["יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 18).take 2 = ["עכבר", "שבים"]) ∧
    (seaMouseImpure true true = true ∧ seaMouseImpure false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 49).take 4 = ["להוציא", "ספק", "טומאה", "צפה"]) ∧
    (doubtImpure true d = false ∧ doubtImpure false true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SeaMouseAndFloatingDoubt
