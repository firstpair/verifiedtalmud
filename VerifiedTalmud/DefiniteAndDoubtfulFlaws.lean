import VerifiedTalmud.Catalog
/-! 74a:12–13. The first flag marks a mamzer, the second a foundling; the first clause already taught that these may marry each other. The first flag marks that the first spouse’s flaw is definite, the second the other’s; definite with definite is permitted, while either doubtful is forbidden. ר"א here is left unnamed; Rabbi Yehuda of the mishna is taken as Rabbi Yehuda bar Il’ai. -/
namespace Talmud.DefiniteAndDoubtfulFlaws
open Catalog

def paragraph12 : List String := ["גמ׳", "מאי", "כל", "האסורין", "לבא", "בקהל", "אילימא", "ממזירי", "ונתיני", "שתוקי", "ואסופי", "הא", "תנא", "ליה", "רישא", "ממזירי", "ונתיני", "שתוקי", "ואסופי", "מותרים", "לבא", "זה", "בזה"]
def paragraph13 : List String := ["ותו", "ר'", "יהודה", "אוסר", "אהייא", "אילימא", "אודאן", "בספיקן", "הא", "מדקתני", "סיפא", "ר\"א", "אומר", "ודאן", "בודאן", "מותר", "ודאן", "בספיקן", "וספיקן", "בספיקן", "אסור", "מכלל", "דר'", "יהודה", "לא", "סבירא", "ליה"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayMarryEachOther (definiteA definiteB : Bool) := definiteA && definiteB
abbrev alreadyTaught (mamzer foundling : Bool) := mamzer && foundling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 3 = ["ותו", "ר'", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 8 = ["הא", "תנא", "ליה", "רישא", "ממזירי", "ונתיני", "שתוקי", "ואסופי"]) ∧
    (alreadyTaught true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 3 = ["ודאן", "בודאן", "מותר"]) ∧
    (mayMarryEachOther true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DefiniteAndDoubtfulFlaws
