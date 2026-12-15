import VerifiedTalmud.Catalog
/-! 35b:11–12. All divine-looking names in the Lot story are profane except the one in “Not so, my Lord”, which is sacred. The first flag is the default status of names in the story; the second that this name is the stated exception. All in Naboth are sacred and all in Micah profane, with no exception for the first Tanna. Micah of Judges is left unnamed: the catalog’s Micah is the prophet. The baraita’s ר"א is left unnamed. -/
namespace Talmud.HolyAndProfaneNamesOfLotAndNaboth
open Catalog

def paragraph11 : List String := ["כל", "שמות", "האמורים", "בלוט", "חול", "חוץ", "מזה", "שהוא", "קדש", "שנאמר", "(בראשית", "יט,", "יח)", "ויאמר", "לוט", "אליהם", "אל", "נא", "אדני", "הנה", "נא", "מצא", "עבדך", "חן", "בעיניך", "וגו'", "מי", "שיש", "בידו", "להמית", "ולהחיות", "זה", "הקדוש", "ברוך", "הוא"]
def paragraph12 : List String := ["כל", "שמות", "האמורים", "בנבות", "קדש", "במיכה", "חול", "ר\"א", "אומר", "בנבות", "קדש", "במיכה", "יש", "מהן", "חול", "ויש", "מהן", "קדש", "אלף", "למד", "חול", "יוד", "הי", "קדש", "חוץ", "מזה", "שאלף", "למד", "והוא", "קדש", "(שופטים", "יח,", "לא)", "כל", "ימי", "היות", "בית", "האלהים", "בשילה"]

def words : List String := paragraph11 ++ paragraph12
abbrev sacredName (storyDefault isException : Bool) := storyDefault != isException

def inPassage (p : Person) : Bool :=
  if p = «lot» then decide ((words.drop 14).take 1 = ["לוט"]) else
  if p = «navot» then decide ((words.drop 38).take 1 = ["בנבות"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «lot» = true ∧
     inPassage «navot» = true ∧
     (words.drop 0).take 9 = ["כל", "שמות", "האמורים", "בלוט", "חול", "חוץ", "מזה", "שהוא", "קדש"]) ∧
    (sacredName false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    (inPassage «lot» = true ∧
     inPassage «navot» = true ∧
     (words.drop 35).take 7 = ["כל", "שמות", "האמורים", "בנבות", "קדש", "במיכה", "חול"]) ∧
    (sacredName d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HolyAndProfaneNamesOfLotAndNaboth
