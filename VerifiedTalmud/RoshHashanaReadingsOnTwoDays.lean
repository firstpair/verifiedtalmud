import VerifiedTalmud.Catalog
/-! 31a:9–10. The baraita gives “the seventh month” or, some say, “the Lord remembered Sarah” with Hannah’s prayer; the binding is not read. The flags mark a two-day festival and its second day. The first day follows “some say”, Sarah; the next day “God tested Abraham”. -/
namespace Talmud.RoshHashanaReadingsOnTwoDays
open Catalog

def paragraph9 : List String := ["בראש", "השנה", "(במדבר", "כט,", "א)", "בחדש", "השביעי", "ומפטירין", "(ירמיהו", "לא,", "כ)", "הבן", "יקיר", "לי", "אפרים", "ויש", "אומרים", "(בראשית", "כא,", "א)", "וה'", "פקד", "את", "שרה", "ומפטירין", "(שמואל", "א", "ב,", "א)", "בחנה"]
def paragraph10 : List String := ["והאידנא", "דאיכא", "תרי", "יומי", "יומא", "קמא", "כיש", "אומרים", "למחר", "(בראשית", "כב,", "א)", "והאלהים", "נסה", "את", "אברהם", "ומפטירין", "הבן", "יקיר"]

def words : List String := paragraph9 ++ paragraph10
abbrev readsAkedah (twoDays secondDay : Bool) := twoDays && secondDay

def inPassage (p : Person) : Bool :=
  if p = «sarah» then decide ((words.drop 23).take 1 = ["שרה"]) else
  if p = «hannah» then decide ((words.drop 29).take 1 = ["בחנה"]) else
  if p = «abraham» then decide ((words.drop 45).take 1 = ["אברהם"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «sarah» = true ∧
     inPassage «hannah» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 21).take 4 = ["פקד", "את", "שרה", "ומפטירין"]) ∧
    (readsAkedah false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «sarah» = true ∧
     inPassage «hannah» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 34).take 4 = ["יומא", "קמא", "כיש", "אומרים"]) ∧
    (readsAkedah true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RoshHashanaReadingsOnTwoDays
