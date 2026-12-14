import VerifiedTalmud.Catalog
/-! 36b:5–6. A true flag marks the stem end and a false flag the blossom. A true flag means it is present when the fruit finishes ripening. -/
namespace Talmud.ProtectorAtRipening
open Catalog

def paragraph5 : List String := ["איתיביה", "אביי", "פיטמא", "של", "רמון", "מצטרפת", "והנץ", "שלו", "אין", "מצטרף", "מדקאמר", "הנץ", "שלו", "אין", "מצטרף", "אלמא", "דלאו", "אוכל", "הוא", "ותנ'", "גבי", "ערלה", "קליפי", "רמון", "והנץ", "שלו", "קליפי", "אגוזים", "והגרעינין", "חייבין", "בערלה"]
def paragraph6 : List String := ["אלא", "אמר", "רבא", "היכא", "אמרינן", "דנעשה", "להו", "שומר", "לפירי", "היכא", "דאיתיה", "בשעת", "גמר", "פירא", "האי", "קפרס", "ליתיה", "בשעת", "גמר", "פירא"]

def words : List String := paragraph5 ++ paragraph6
abbrev joins (isStem : Bool) := isStem
abbrev protector (atRipening : Bool) := atRipening

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 33).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["פיטמא", "של", "רמון", "מצטרפת", "והנץ", "שלו", "אין", "מצטרף"]) ∧
    (joins s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 5 = ["היכא", "דאיתיה", "בשעת", "גמר", "פירא"]) ∧
    (protector r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ProtectorAtRipening
