import VerifiedTalmud.Catalog
/-! 78a:18–19. Rava’s rule on 78b:1 ordinarily excludes hybrids under the word seh. The baraita explicitly includes them in the parent and offspring prohibition. On 78b:1 the word “or” supplies an express extension. Among pure and hybrid animals this changes only the hybrid case. -/
namespace Talmud.HybridExceptionForMotherAndYoung
open Catalog

def paragraph18 : List String := ["אי", "מה", "קדשים", "כלאים", "לא", "אף", "אותו", "ואת", "בנו", "כלאים", "לא", "אלמה", "תניא", "אותו", "ואת", "בנו", "נוהג", "בכלאים", "ובכוי"]
def paragraph19 : List String := ["ועוד", "שה", "כתיב", "ואמר", "רבא"]

def words : List String := paragraph18 ++ paragraph19
def context78bp1 : List String := ["זה", "בנה", "אב", "כל", "מקום", "שנאמר", "שה", "אינו", "אלא", "להוציא", "את", "הכלאים", "אמר", "קרא", "או", "לרבות", "את", "הכלאים"]
def included (hybrid explicitExtension : Bool) := !hybrid || explicitExtension

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["אותו", "ואת", "בנו", "נוהג", "בכלאים", "ובכוי"] ∧
     (words.drop 20).take 4 = ["שה", "כתיב", "ואמר", "רבא"]) ∧
    ((context78bp1.drop 3).take 15 = ["כל", "מקום", "שנאמר", "שה", "אינו", "אלא", "להוציא", "את", "הכלאים", "אמר", "קרא", "או", "לרבות", "את", "הכלאים"] ∧ (included true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (hybrid : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 5 = ["ועוד", "שה", "כתיב", "ואמר", "רבא"]) ∧
    ((context78bp1.drop 3).take 15 = ["כל", "מקום", "שנאמר", "שה", "אינו", "אלא", "להוציא", "את", "הכלאים", "אמר", "קרא", "או", "לרבות", "את", "הכלאים"] ∧ (included hybrid true ≠ included hybrid false ↔ hybrid = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases hybrid <;> decide

end Talmud.HybridExceptionForMotherAndYoung
