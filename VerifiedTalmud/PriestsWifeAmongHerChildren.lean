import VerifiedTalmud.Catalog
/-! 27b:18–20. He gave her a house in his courtyard (first flag) and she went out at the head of her children and came in at their end (second flag); both are needed. A divorced wife may not marry and live in his vicinity; the second flag marks his courtyard. -/
namespace Talmud.PriestsWifeAmongHerChildren
open Catalog

def paragraph18 : List String := ["גמ׳", "תנא", "ואעפ\"כ", "ייחד", "לה", "בית", "בחצרו", "וכשהיא", "יוצאה", "יוצאה", "בראש", "בניה", "וכשהיא", "נכנסת", "נכנסת", "בסוף", "בניה"]
def paragraph19 : List String := ["בעי", "אביי", "מהו", "לעשות", "בגרושה", "כן", "התם", "הוא", "דבשבויה", "הקילו", "אבל", "הכא", "לא", "או", "דלמא", "לא", "שנא"]
def paragraph20 : List String := ["ת\"ש", "דתניא", "המגרש", "את", "אשתו", "לא", "תנשא", "בשכונתו"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev guarded (houseInCourtyard ledByChildren : Bool) := houseInCourtyard && ledByChildren
abbrev mayLiveNear (divorced inHisCourtyard : Bool) := !(divorced && inHisCourtyard)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 18).take 3 = ["אביי", "מהו", "לעשות"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 3 = ["יוצאה", "בראש", "בניה"]) ∧
    (guarded true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 36).take 6 = ["המגרש", "את", "אשתו", "לא", "תנשא", "בשכונתו"]) ∧
    (mayLiveNear true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PriestsWifeAmongHerChildren
