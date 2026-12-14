import VerifiedTalmud.Catalog
/-! 10a:5–8. The first flag marks taking hold for one person to the detriment of others, the second a finder employed by the one he acts for. Lifting a find for another is like seizing for a creditor to the loss of others, so the fellow does not acquire. A worker hired for general work that day finds for his employer, so the employer acquires through him. -/
namespace Talmud.PickingUpAFindForAFriend
open Catalog

def paragraph5 : List String := ["רב", "נחמן", "ורב", "חסדא", "דאמרי", "תרוייהו", "המגביה", "מציאה", "לחבירו", "לא", "קנה", "חבירו"]
def paragraph6 : List String := ["מאי", "טעמא", "הוי", "תופס", "לבעל", "חוב", "במקום", "שחב", "לאחרים", "והתופס", "לבעל", "חוב", "במקום", "שחב", "לאחרים", "לא", "קנה"]
def paragraph7 : List String := ["איתיביה", "רבא", "לרב", "נחמן", "מציאת", "פועל", "לעצמו"]
def paragraph8 : List String := ["במה", "דברים", "אמורים", "בזמן", "שאמר", "לו", "בעל", "הבית", "נכש", "עמי", "היום", "עדור", "עמי", "היום", "אבל", "אמר", "לו", "עשה", "עמי", "מלאכה", "היום", "מציאתו", "של", "בעל", "הבית", "הוא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev acquiresForOther (harmsOthers employedForIt : Bool) := !harmsOthers || employedForIt

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 4 = ["רב", "נחמן", "ורב", "חסדא"]) else
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["ורב", "חסדא"]) else
  if p = «rava» then decide ((words.drop 29).take 2 = ["איתיביה", "רבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["המגביה", "מציאה", "לחבירו", "לא", "קנה", "חבירו"]) ∧
    (acquiresForOther true false = false ∧ acquiresForOther false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 57).take 4 = ["מציאתו", "של", "בעל", "הבית"]) ∧
    (acquiresForOther h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PickingUpAFindForAFriend
