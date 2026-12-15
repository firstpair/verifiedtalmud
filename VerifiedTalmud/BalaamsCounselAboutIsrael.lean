import VerifiedTalmud.Catalog
/-! 57a:2–3. Balaam quotes “You shall not seek their peace or their good all your days”. The first flag marks Balaam as the speaker; the second that the question is whether to seek Israel’s good. Seek their good, not their harm: whoever touches them touches the apple of His eye. The figure raised in this paragraph is left unnamed: the catalog entry for that name may be a different man. -/
namespace Talmud.BalaamsCounselAboutIsrael
open Catalog

def paragraph2 : List String := ["אזל", "אסקיה", "לבלעם", "בנגידא", "אמר", "ליה", "מאן", "חשיב", "בההוא", "עלמא", "א\"ל", "ישראל", "מהו", "לאידבוקי", "בהו", "א\"ל", "(דברים", "כג,", "ז)", "לא", "תדרוש", "שלומם", "וטובתם", "כל", "הימים", "א\"ל", "דיניה", "דההוא", "גברא", "במאי", "א\"ל", "בשכבת", "זרע", "רותחת"]
def paragraph3 : List String := ["אזל", "אסקיה", "[ליש\"ו]", "בנגידא", "(לפושעי", "ישראל)", "א\"ל", "מאן", "חשיב", "בההוא", "עלמא", "א\"ל", "ישראל", "מהו", "לאדבוקי", "בהו", "א\"ל", "טובתם", "דרוש", "רעתם", "לא", "תדרוש", "כל", "הנוגע", "בהן", "כאילו", "נוגע", "בבבת", "עינו"]

def words : List String := paragraph2 ++ paragraph3
abbrev counselsSeekingGood (isBalaam askedGood : Bool) := !isBalaam && askedGood

def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((words.drop 2).take 1 = ["לבלעם"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «balaam» = true ∧
     (words.drop 19).take 6 = ["לא", "תדרוש", "שלומם", "וטובתם", "כל", "הימים"]) ∧
    (counselsSeekingGood true g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «balaam» = true ∧
     (words.drop 51).take 5 = ["טובתם", "דרוש", "רעתם", "לא", "תדרוש"]) ∧
    (counselsSeekingGood false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BalaamsCounselAboutIsrael
