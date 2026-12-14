import VerifiedTalmud.Catalog
/-! 91b:11–12. The first flag says the very produce put into the owner’s vessels is required; the second that he eats from the vine he works on. If the same kind suffices he may eat from another vine. The first flag says the same vine is required; the second that the vine has long branches. Rav Sheisha son of Rav Idi answers with long branches, which let the ox work at one end and eat at the other. -/
namespace Talmud.LaborerOnAnotherVine
open Catalog

def paragraph11 : List String := ["גמ׳", "איבעיא", "להו", "עושה", "בגפן", "זה", "מהו", "שיאכל", "בגפן", "אחר", "ממין", "שאתה", "נותן", "לכליו", "של", "בעל", "הבית", "בעינן", "והא", "איכא", "או", "דלמא", "ממה", "שאתה", "נותן", "לכליו", "של", "בעל", "הבית", "בעינן", "והא", "ליכא"]
def paragraph12 : List String := ["ואם", "תמצי", "לומר", "עושה", "בגפן", "זה", "לא", "יאכל", "בגפן", "אחר", "שור", "במחובר", "היכי", "אכיל", "אמר", "רב", "שישא", "בריה", "דרב", "אידי", "בשרכא"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayEatOtherVine (requireSameProduce sameVine : Bool) : Bool := !requireSameProduce || sameVine
abbrev oxCanEat (sameVineRequired longBranch : Bool) : Bool := !sameVineRequired || longBranch

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 46).take 6 = ["אמר", "רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 10).take 10 = ["ממין", "שאתה", "נותן", "לכליו", "של", "בעל", "הבית", "בעינן", "והא", "איכא"]) ∧
    (mayEatOtherVine false v = true ∧ mayEatOtherVine true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 46).take 7 = ["אמר", "רב", "שישא", "בריה", "דרב", "אידי", "בשרכא"]) ∧
    (oxCanEat true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LaborerOnAnotherVine
