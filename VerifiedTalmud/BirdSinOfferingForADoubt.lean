import VerifiedTalmud.Catalog
/-! 29a:15–16. The flags mark an offering brought for a doubt and a bird offering. A bird sin-offering brought for a doubt is not eaten. The first flag marks that the male brings for a doubt from the kind he brings for a certainty, the second the comparison of female to male in the verse. Through the comparison the female does the same. -/
namespace Talmud.BirdSinOfferingForADoubt
open Catalog

def paragraph15 : List String := ["וסבר", "רבי", "יוסי", "הכי", "והתניא", "ר'", "יוסי", "ברבי", "יהודה", "אומר", "מנין", "לחטאת", "העוף", "שהיא", "באה", "על", "הספק", "שאינה", "נאכלת", "תלמוד", "לומר", "(ויקרא", "טו,", "לג)", "והזב", "את", "זובו", "לזכר", "ולנקבה", "מקיש", "נקבה", "לזכר", "מה", "זכר", "מביא", "קרבן", "על", "הודאי", "אף", "נקבה", "מביאה", "קרבן", "על", "הודאי", "ומה", "זכר", "מביא", "על", "הספק", "אף", "נקבה", "מביאה", "על", "הספק"]
def paragraph16 : List String := ["ומה", "זכר", "ממין", "שהוא", "מביא", "על", "הודאי", "מביא", "על", "הספק", "אף", "נקבה", "ממין", "שהיא", "מביאה", "על", "הודאי", "מביאה", "על", "הספק", "אי", "מה", "זכר", "מביא", "קרבן", "ונאכל", "אף", "נקבה", "מביאה", "קרבן", "ונאכל", "אמרת"]

def words : List String := paragraph15 ++ paragraph16
abbrev eaten (forDoubt bird : Bool) : Bool := !(forDoubt && bird)
abbrev femaleBringsForDoubt (maleBrings compared : Bool) : Bool := maleBrings && compared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 5).take 4 = ["ר'", "יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 10).take 9 = ["מנין", "לחטאת", "העוף", "שהיא", "באה", "על", "הספק", "שאינה", "נאכלת"]) ∧
    (eaten true true = false ∧ eaten false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 64).take 10 = ["אף", "נקבה", "ממין", "שהיא", "מביאה", "על", "הודאי", "מביאה", "על", "הספק"]) ∧
    (femaleBringsForDoubt true true = true ∧ femaleBringsForDoubt m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BirdSinOfferingForADoubt
