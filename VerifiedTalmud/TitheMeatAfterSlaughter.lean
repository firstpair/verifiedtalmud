import VerifiedTalmud.Catalog
/-! 31b:18–20. The first flag records that the animal is alive, the second that a rabbinic decree applies. The verse links “it shall not be redeemed” to substitution, which works only while the animal lives. Only an item appraised while the animal lives, its meat, falls under the decree; the hide, fat, sinews and horns do not. -/
namespace Talmud.TitheMeatAfterSlaughter
open Catalog

def paragraph18 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דכתיב", "(ויקרא", "כז,", "לג)", "והיה", "הוא", "ותמורתו", "יהיה", "קודש", "לא", "יגאל"]
def paragraph19 : List String := ["אימתי", "עושה", "תמורה", "מחיים", "אימתי", "אינו", "נגאל", "מחיים", "הא", "לאחר", "שחיטה", "נגאל", "ורבנן", "ההוא", "דגזרו", "לאחר", "שחיטה", "אטו", "לפני", "שחיטה"]
def paragraph20 : List String := ["דבר", "הנישום", "מחיים", "גזור", "רבנן", "לאחר", "שחיטה", "אטו", "לפני", "שחיטה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev maySell (alive decreeApplies : Bool) := !alive && !decreeApplies
abbrev decree (appraisedAlive : Bool) := appraisedAlive

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "מנא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 4 = ["הא", "לאחר", "שחיטה", "נגאל"]) ∧
    (maySell true d = false ∧ maySell false false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 36).take 7 = ["דבר", "הנישום", "מחיים", "גזור", "רבנן", "לאחר", "שחיטה"]) ∧
    (maySell false (decree true) = false ∧ maySell false (decree false) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TitheMeatAfterSlaughter
