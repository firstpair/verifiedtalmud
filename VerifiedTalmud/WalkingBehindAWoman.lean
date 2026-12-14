import VerifiedTalmud.Catalog
/-! 61a:23–24. His objection extends the reading from Elkanah and Elisha to Manoah. A true flag means the women walk behind the man. -/
namespace Talmud.WalkingBehindAWoman
open Catalog

def paragraph23 : List String := ["מתקיף", "לה", "רב", "נחמן", "בר", "יצחק", "אלא", "מעתה", "גבי", "אלקנה", "דכתיב", "וילך", "אלקנה", "אחרי", "אשתו", "וגבי", "אלישע", "דכתיב", "(מלכים", "ב", "ד,", "ל)", "ויקם", "וילך", "אחריה", "הכי", "נמי", "אחריה", "ממש", "אלא", "אחרי", "דבריה", "ואחרי", "עצתה", "הכא", "נמי", "אחרי", "דבריה", "ואחרי", "עצתה"]
def paragraph24 : List String := ["א\"ר", "אשי", "ולמאי", "דקאמר", "רב", "נחמן", "מנוח", "עם", "הארץ", "היה", "אפי'", "בי", "רב", "נמי", "לא", "קרא", "שנאמר", "(בראשית", "כד,", "סא)", "ותקם", "רבקה", "ונערותיה", "ותרכבנה", "על", "הגמלים", "ותלכנה", "אחרי", "האיש", "ולא", "לפני", "האיש"]

def words : List String := paragraph23 ++ paragraph24
abbrev followsCounsel (p : Person) : Bool := decide (p = «elkanah») || decide (p = «elisha») || decide (p = «manoah»)
abbrev proper (womanBehind : Bool) := womanBehind

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 3).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «elkanah» then decide ((words.drop 9).take 1 = ["אלקנה"]) else
  if p = «elisha» then decide ((words.drop 16).take 1 = ["אלישע"]) else
  if p = «manoah» then decide ((words.drop 46).take 1 = ["מנוח"]) else
  if p = «rebecca» then decide ((words.drop 61).take 1 = ["רבקה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «elkanah» = true ∧
     inPassage «elisha» = true ∧
     inPassage «manoah» = true ∧
     inPassage «rebecca» = true ∧
     (words.drop 11).take 4 = ["וילך", "אלקנה", "אחרי", "אשתו"] ∧
     (words.drop 29).take 5 = ["אלא", "אחרי", "דבריה", "ואחרי", "עצתה"]) ∧
    (followsCounsel «elkanah» = true ∧ followsCounsel «elisha» = true ∧ followsCounsel «manoah» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «elkanah» = true ∧
     inPassage «elisha» = true ∧
     inPassage «manoah» = true ∧
     inPassage «rebecca» = true ∧
     (words.drop 66).take 6 = ["ותלכנה", "אחרי", "האיש", "ולא", "לפני", "האיש"]) ∧
    (proper w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WalkingBehindAWoman
