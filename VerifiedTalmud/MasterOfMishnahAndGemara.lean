import VerifiedTalmud.Catalog
/-! 145b:9–10. A false first flag is the master of Mishnah, whom Rav calls the one of good heart. Rava reverses the assignment: the one who moves stones and is pained is the master of Mishnah. -/
namespace Talmud.MasterOfMishnahAndGemara
open Catalog

def paragraph9 : List String := ["אמר", "רבי", "זירא", "אמר", "רב", "מאי", "דכתיב", "(משלי", "טו,", "טו)", "כל", "ימי", "עני", "רעים", "זה", "בעל", "גמרא", "וטוב", "לב", "משתה", "תמיד", "זה", "בעל", "משנה"]
def paragraph10 : List String := ["רבא", "אמר", "איפכא", "והיינו", "דאמר", "רב", "משרשיא", "משמיה", "דרבא", "מאי", "דכתיב", "(קהלת", "י,", "ט)", "מסיע", "אבנים", "יעצב", "בהם", "בוקע", "עצים", "יסכן", "בם", "מסיע", "אבנים", "יעצב", "בהן", "אלו", "בעלי", "משנה", "בוקע", "עצים", "יסכן", "בם", "אלו", "בעלי", "גמרא"]

def words : List String := paragraph9 ++ paragraph10
abbrev hardLot (masterOfGemara reversed : Bool) := masterOfGemara != reversed

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "מאי"]) else
  if p = «rava» then decide ((words.drop 24).take 3 = ["רבא", "אמר", "איפכא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 29).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 10).take 7 = ["כל", "ימי", "עני", "רעים", "זה", "בעל", "גמרא"]) ∧
    (hardLot g false = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 46).take 7 = ["מסיע", "אבנים", "יעצב", "בהן", "אלו", "בעלי", "משנה"]) ∧
    (hardLot g true = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MasterOfMishnahAndGemara
