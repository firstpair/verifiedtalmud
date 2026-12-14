import VerifiedTalmud.Catalog
/-! 41a:18–20. Three months; the definition gives the months still to wait. The first flag marks a widow and the second Rabbi Yose’s view. The first tanna forbids all; Rabbi Yose lets all be betrothed except the widow. Rabbi Yehuda’s distinction is not modeled. -/
namespace Talmud.BetrothalWithinThreeMonths
open Catalog

def paragraph18 : List String := ["מתני׳", "היבמה", "לא", "תחלוץ", "ולא", "תתייבם", "עד", "שיש", "לה", "שלשה", "חדשים", "וכן", "כל", "שאר", "הנשים", "לא", "יתארסו", "ולא", "ינשאו", "עד", "שיהו", "להן", "שלשה", "חדשים", "אחד", "בתולות", "ואחד", "בעולות", "אחד", "גרושות", "ואחד", "אלמנות", "אחד", "נשואות", "ואחד", "ארוסות"]
def paragraph19 : List String := ["רבי", "יהודה", "אומר", "הנשואות", "יתארסו", "והארוסות", "ינשאו", "חוץ", "מן", "הארוסות", "שביהודה", "מפני", "שלבו", "גס", "בה"]
def paragraph20 : List String := ["ר'", "יוסי", "אומר", "כל", "הנשים", "יתארסו", "חוץ", "מן", "האלמנה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev monthsLeft (waited : Nat) : Nat := 3 - waited
abbrev mayBetroth (widow yoseView : Bool) := yoseView && !widow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 3 = ["יהודה", "אומר", "הנשואות"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 52).take 3 = ["יוסי", "אומר", "כל"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 5 = ["עד", "שיש", "לה", "שלשה", "חדשים"]) ∧
    (monthsLeft 3 = 0 ∧ monthsLeft 0 = 3 ∧ monthsLeft w + w ≥ 3) := by
  refine ⟨by decide, ?_⟩
  unfold monthsLeft
  omega

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 54).take 6 = ["כל", "הנשים", "יתארסו", "חוץ", "מן", "האלמנה"]) ∧
    (mayBetroth w false = false ∧ mayBetroth w true = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BetrothalWithinThreeMonths
