import VerifiedTalmud.Catalog
/-! 5a:18–19. Rav Zevid, in Rava’s name, first said that one category could be derived from the other when they share a trait; he then said that one cannot be derived from the other. The first flag marks that final view, the second a shared trait. Rav Mesharshiyya explains in Rava’s name. The flags mark a living spirit in the source and in the target; Fire has none, so it cannot be derived from living categories. -/
namespace Talmud.OneCategoryNotDerivedFromAnother
open Catalog

def paragraph18 : List String := ["לא", "הרי", "השור", "כהרי", "המבעה", "מאי", "קאמר", "אמר", "רב", "זביד", "משמיה", "דרבא", "הכי", "קאמר", "לכתוב", "רחמנא", "חדא", "ותיתי", "אידך", "מיניה", "הדר", "אמר", "חדא", "מחדא", "לא", "אתיא"]
def paragraph19 : List String := ["ולא", "זה", "וזה", "שיש", "בהן", "רוח", "חיים", "מאי", "קאמר", "אמר", "רב", "משרשיא", "משמיה", "דרבא", "הכי", "קאמר"]

def words : List String := paragraph18 ++ paragraph19
abbrev mustWriteBoth (retracted sameTrait : Bool) := retracted || !sameTrait
abbrev deriveFrom (sourceLiving targetLiving : Bool) := sourceLiving == targetLiving

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 8).take 2 = ["רב", "זביד"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 36).take 2 = ["רב", "משרשיא"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["דרבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 6 = ["הדר", "אמר", "חדא", "מחדא", "לא", "אתיא"]) ∧
    (mustWriteBoth true s = true ∧ mustWriteBoth false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 7 = ["ולא", "זה", "וזה", "שיש", "בהן", "רוח", "חיים"]) ∧
    (deriveFrom true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OneCategoryNotDerivedFromAnother
