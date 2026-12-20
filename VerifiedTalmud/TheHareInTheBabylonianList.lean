import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9b:3. Compare Hebrew letters only. Removing the definite article from the animal word gives exactly the letters of the wife’s name in the Babylonian account. Compare the original noun with the replacement description, omitting the direct object marker in both cases. The test checks the resemblance behind the reported concern, without inferring anything about a Greek text. -/
namespace Talmud.TheHareInTheBabylonianList
open Catalog

def words : List String := ["וכתבו", "לו", "את", "צעירת", "הרגלים", "ולא", "כתבו", "לו", "(ויקרא", "יא,", "ו)", "את", "הארנבת", "מפני", "שאשתו", "של", "תלמי", "ארנבת", "שמה", "שלא", "יאמר", "שחקו", "בי", "היהודים", "והטילו", "שם", "אשתי", "בתורה:"]


def letters (s : List String) : List Char :=
  (s.flatMap String.toList).filter fun c => decide ('א' ≤ c ∧ c ≤ 'ת')
def original := (words.drop 12).take 1
def rendering := (words.drop 2).take 3
def personal := (words.drop 17).take 1
def sharesName (s : List String) :=
  decide ((letters s).drop 1 = letters personal)

def inPassage (p : Person) : Bool :=
  if p = «king-ptolemy» then decide ((words.drop 16).take 1 = ["תלמי"]) else
  if p = «arnevet-wife-of-ptolemy» then decide ((words.drop 17).take 2 = ["ארנבת", "שמה"]) else
  false

theorem dropTheArticle :
    (inPassage «king-ptolemy» = true ∧
     inPassage «arnevet-wife-of-ptolemy» = true ∧
     (words.drop 5).take 14 = ["ולא", "כתבו", "לו", "(ויקרא", "יא,", "ו)", "את", "הארנבת", "מפני", "שאשתו", "של", "תלמי", "ארנבת", "שמה"]) ∧
    (letters original = 'ה' :: letters personal ∧ original ≠ personal ∧ (letters personal).length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem substitution (substitute : Bool) :
    (inPassage «king-ptolemy» = true ∧
     inPassage «arnevet-wife-of-ptolemy» = true ∧
     (words.drop 0).take 5 = ["וכתבו", "לו", "את", "צעירת", "הרגלים"] ∧
     (words.drop 19).take 9 = ["שלא", "יאמר", "שחקו", "בי", "היהודים", "והטילו", "שם", "אשתי", "בתורה:"]) ∧
    (sharesName (if substitute then rendering.drop 1 else original) = true ↔ substitute = false) := by
  refine ⟨by decide, ?_⟩
  cases substitute <;> decide

end Talmud.TheHareInTheBabylonianList
