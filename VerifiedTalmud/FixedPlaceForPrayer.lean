import VerifiedTalmud.Catalog
/-! 7b:23–25. His enemies fall beneath him. At first the wicked mean to afflict, and in the end to destroy. -/
namespace Talmud.FixedPlaceForPrayer
open Catalog

def paragraph23 : List String := ["וא\"ר", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "כל", "הקובע", "מקום", "לתפלתו", "אויביו", "נופלים", "תחתיו", "שנאמר", "(שמואל", "ב", "ז,", "י)", "ושמתי", "מקום", "לעמי", "לישראל", "ונטעתיו", "ושכן", "תחתיו", "ולא", "ירגז", "עוד", "ולא", "יוסיפו", "בני", "עולה", "לענותו", "כאשר", "בראשונה"]
def paragraph24 : List String := ["רב", "הונא", "רמי", "כתיב", "לענותו", "וכתיב", "לכלותו"]
def paragraph25 : List String := ["בתחלה", "לענותו", "ולבסוף", "לכלותו:"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev enemiesFall (fixedPlace prays : Bool) := fixedPlace && prays
abbrev aimIsDestruction (atStart atEnd : Bool) := atEnd && !atStart

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 1 = ["יוחי"]) else
  if p = «rav-huna» then decide ((words.drop 36).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 7 = ["כל", "הקובע", "מקום", "לתפלתו", "אויביו", "נופלים", "תחתיו"]) ∧
    (enemiesFall true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 43).take 3 = ["בתחלה", "לענותו", "ולבסוף"]) ∧
    (aimIsDestruction false true = true ∧ aimIsDestruction true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FixedPlaceForPrayer
