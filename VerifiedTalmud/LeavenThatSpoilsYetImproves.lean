import VerifiedTalmud.Catalog
/-! 68a:10–11. First flag: the view of Rabbi Meir; second: the forbidden leaven detracts from the flavor. Rabbi Meir forbids even what detracts; Rabbi Shimon permits it; the leavened dough looks like a case of detracting from the outset in which they disagree. Third flag: the dough can leaven other batches. Even if the leaven spoils its taste, the dough is improved as a starter, so it is forbidden on every view. -/
namespace Talmud.LeavenThatSpoilsYetImproves
open Catalog

def paragraph10 : List String := ["והא", "הכא", "דפגם", "מעיקרא", "הוא", "ופליגי"]
def paragraph11 : List String := ["א\"ר", "זירא", "שאני", "עיסה", "הואיל", "וראויה", "לחמע", "בה", "כמה", "עיסות", "אחרות"]

def words : List String := paragraph10 ++ paragraph11
abbrev forbiddenBy (meirView detracts : Bool) : Bool := meirView || !detracts
abbrev forbiddenDough (meirView detracts leavensOthers : Bool) : Bool := meirView || !detracts || leavensOthers

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 7).take 1 = ["זירא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 6 = ["והא", "הכא", "דפגם", "מעיקרא", "הוא", "ופליגי"]) ∧
    (forbiddenBy true true = true ∧ forbiddenBy false true = false ∧ forbiddenBy m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d l : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 8).take 9 = ["שאני", "עיסה", "הואיל", "וראויה", "לחמע", "בה", "כמה", "עיסות", "אחרות"]) ∧
    (forbiddenDough false true true = true ∧ forbiddenDough false true false = false ∧ forbiddenDough true d l = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.LeavenThatSpoilsYetImproves
