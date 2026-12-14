import VerifiedTalmud.Catalog
/-! 32b:5–6. The first flag says the verse speaks of revisiting rather than remembering, the second selects Rabbi Yosei’s view. Rabbi Yosei counts such verses, Rabbi Yehuda does not. Both are the Tannaim Rabbi Yosei ben Ḥalafta and Rabbi Yehuda bar Ilai. The first flag says the verse concerns an individual, the second that many descend from that individual. Since a multitude came from Sarah, her revisiting counts as that of the many. -/
namespace Talmud.RevisitingSarahCountsAsMany
open Catalog

def paragraph5 : List String := ["פקדונות", "הרי", "הן", "כזכרונות", "כגון", "(בראשית", "כא,", "א)", "וה'", "פקד", "את", "שרה", "וכגון", "(שמות", "ג,", "טז)", "פקוד", "פקדתי", "אתכם", "דברי", "ר'", "יוסי", "ר'", "יהודה", "אומר", "אינן", "כזכרונות"]
def paragraph6 : List String := ["ולר'", "יוסי", "נהי", "נמי", "דפקדונות", "הרי", "הן", "כזכרונות", "וה'", "פקד", "את", "שרה", "פקדון", "דיחיד", "הוא", "כיון", "דאתו", "רבים", "מינה", "כרבים", "דמיא"]

def words : List String := paragraph5 ++ paragraph6
abbrev remembranceVerse (revisiting yoseView : Bool) := !revisiting || yoseView
abbrev collective (individual manyDescend : Bool) := !individual || manyDescend

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 3 = ["דברי", "ר'", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 4 = ["ר'", "יהודה", "אומר", "אינן"]) else
  false

theorem textualCase (v y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["פקדונות", "הרי", "הן", "כזכרונות"]) ∧
    (remembranceVerse v y = false ↔ v = true ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases y <;> decide

theorem consequence (i m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 6 = ["כיון", "דאתו", "רבים", "מינה", "כרבים", "דמיא"]) ∧
    (collective i m = false ↔ i = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases m <;> decide

end Talmud.RevisitingSarahCountsAsMany
