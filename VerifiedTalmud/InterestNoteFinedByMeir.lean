import VerifiedTalmud.Catalog
/-! 94b:8–10. The first flag marks the principal (as against the interest), the second Rabbi Meir’s view. ר"מ is read as Rabbi Meir. Rabbi Meir fines the lender: he collects neither principal nor interest. The Rabbis let him collect the principal but not the interest. -/
namespace Talmud.InterestNoteFinedByMeir
open Catalog

def paragraph8 : List String := ["ת\"ש", "שטר", "שיש", "בו", "רבית", "קונסין", "אותו", "ואינו", "גובה", "לא", "את", "הקרן", "ולא", "את", "הרבית", "דברי", "ר\"מ"]
def paragraph9 : List String := ["הכי", "השתא", "התם", "משעת", "כתיבה", "הוא", "דעבד", "ליה", "שומא", "הכא", "מי", "יימר", "דערובי", "עריב"]
def paragraph10 : List String := ["ת\"ש", "מסיפא", "וחכ\"א", "גובה", "את", "הקרן", "ואינו", "גובה", "את", "הרבית"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev collects (principal followsMeir : Bool) : Bool := principal && !followsMeir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 15).take 2 = ["דברי", "ר\"מ"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 8 = ["ואינו", "גובה", "לא", "את", "הקרן", "ולא", "את", "הרבית"]) ∧
    (collects p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 7 = ["גובה", "את", "הקרן", "ואינו", "גובה", "את", "הרבית"]) ∧
    (collects true false = true ∧ collects false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InterestNoteFinedByMeir
