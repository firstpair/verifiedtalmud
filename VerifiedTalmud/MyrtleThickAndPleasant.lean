import VerifiedTalmud.Catalog
/-! 32b:14–16. The verse requires a thick (braided) tree, and the olive is not; so whatever else holds, the olive fails. Abaye: “Her ways are ways of pleasantness”, and the oleander pricks; Rava cites “love truth and peace”. Only a tree that also passes this test, the myrtle, qualifies. -/
namespace Talmud.MyrtleThickAndPleasant
open Catalog

def paragraph14 : List String := ["גמ׳", "תנו", "רבנן", "(ויקרא", "כג,", "מ)", "ענף", "עץ", "עבות", "שענפיו", "חופין", "את", "עצו", "ואי", "זה", "הוא", "הוי", "אומר", "זה", "הדס", "ואימא", "זיתא", "בעינן", "עבות", "וליכא"]
def paragraph15 : List String := ["ואימא", "דולבא", "בעינן", "ענפיו", "חופין", "את", "עצו", "וליכא"]
def paragraph16 : List String := ["ואימא", "הירדוף", "אמר", "אביי", "(משלי", "ג,", "יז)", "דרכיה", "דרכי", "נועם", "וליכא", "רבא", "אמר", "מהכא", "(זכריה", "ח,", "יט)", "האמת", "והשלום", "אהבו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev isMyrtle (coversWood thick pleasant : Bool) : Bool := coversWood && thick && pleasant

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 35).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 44).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 5 = ["ואימא", "זיתא", "בעינן", "עבות", "וליכא"]) ∧
    (isMyrtle c false p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 4 = ["דרכיה", "דרכי", "נועם", "וליכא"]) ∧
    (isMyrtle true true false = false ∧ isMyrtle true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MyrtleThickAndPleasant
