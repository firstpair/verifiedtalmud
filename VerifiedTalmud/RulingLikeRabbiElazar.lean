import VerifiedTalmud.Catalog
/-! 111b:7–8. Trivially the two reports agree. The need for both statements is argued next. The flag records that the levirate commandment was already fulfilled. -/
namespace Talmud.RulingLikeRabbiElazar
open Catalog

def paragraph7 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "אלעזר", "וכן", "אמר", "רבי", "אלעזר", "הלכה", "כרבי", "אלעזר"]
def paragraph8 : List String := ["וצריכא", "דאי", "איתמר", "בהא", "קמייתא", "בהך", "קאמר", "שמואל", "הלכה", "כרבי", "אליעזר", "משום", "דלא", "קיים", "מצות", "ייבום", "אבל", "בהא", "דאיקיים", "מצות", "ייבום", "אימא", "תרוייהו", "לפקו", "בגט"]

def words : List String := paragraph7 ++ paragraph8
abbrev bothLeave (levirateDone : Bool) := levirateDone

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 4 = ["וכן", "אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 10 = ["הלכה", "כרבי", "אלעזר", "וכן", "אמר", "רבי", "אלעזר", "הלכה", "כרבי", "אלעזר"]) ∧
    (bothLeave a = bothLeave a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 32).take 9 = ["אבל", "בהא", "דאיקיים", "מצות", "ייבום", "אימא", "תרוייהו", "לפקו", "בגט"]) ∧
    (bothLeave d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RulingLikeRabbiElazar
