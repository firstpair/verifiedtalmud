import VerifiedTalmud.Catalog
/-! 25b:5–6. A true flag denotes the north wind. The flag marks the time after the destruction of the Temple. Rafram bar Pappa, who transmits it, has unresolved namesakes and is not modeled. -/
namespace Talmud.NorthWindSouthWind
open Catalog

def paragraph5 : List String := ["אמר", "רב", "חסדא", "מאי", "דכתיב", "(איוב", "לז,", "כב)", "מצפון", "זהב", "יאתה", "זו", "רוח", "צפונית", "שמזלת", "את", "הזהב", "וכן", "הוא", "אומר", "(ישעיהו", "מו,", "ו)", "הזלים", "זהב", "מכיס"]
def paragraph6 : List String := ["אמר", "רפרם", "בר", "פפא", "אמר", "רב", "חסדא", "מיום", "שחרב", "בית", "המקדש", "לא", "הוגשמה", "רוח", "דרומית", "שנאמר", "(ישעיהו", "ט,", "יט)", "ויגזור", "על", "ימין", "ורעב", "ויאכל", "על", "שמאל", "ולא", "שבעו", "וכתיב", "(תהלים", "פט,", "יג)", "צפון", "וימין", "אתה", "בראתם"]

def words : List String := paragraph5 ++ paragraph6
abbrev cheapensGold (north : Bool) := north
abbrev southRain (afterDestruction : Bool) := !afterDestruction

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 6 = ["זו", "רוח", "צפונית", "שמזלת", "את", "הזהב"]) ∧
    (cheapensGold n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 33).take 8 = ["מיום", "שחרב", "בית", "המקדש", "לא", "הוגשמה", "רוח", "דרומית"]) ∧
    (southRain a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NorthWindSouthWind
