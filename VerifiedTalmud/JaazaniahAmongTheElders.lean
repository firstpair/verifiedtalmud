import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TwoPrincesAtTheEasternGate
import VerifiedTalmud.TheHareInTheBabylonianList
/-! 76b:12. The quotation in Yoma gives Shaphan where the prince in Kiddushin 72b is called son of Azzur. The middle word agrees. A search using the short given name alone would lose the distinction. After the prefixed conjunction in this quotation the whole spelling of the given name in Kiddushin reappears with an added final vav. Compare letters only and preserve the longer form in the source. -/
namespace Talmud.JaazaniahAmongTheElders
open Catalog

def words : List String := ["מאי", "ואני", "באתי", "בדבריך", "היינו", "דכתיב", "(יחזקאל", "ח,", "יא)", "ושבעים", "איש", "מזקני", "[בית]", "ישראל", "ויאזניהו", "בן", "שפן", "עומד", "בתוכם", "עומדים", "לפניהם", "ואיש", "מקטרתו", "בידו", "ועתר", "ענן", "הקטורת", "עולה", "(יחזקאל", "ח,", "ג)", "וישלח", "תבנית", "יד", "ויקחני", "בציצת", "ראשי", "ותשא", "אותי", "רוח", "בין", "הארץ", "ובין", "השמים", "ותבא", "אותי", "ירושלימה", "במראות", "אלהים", "אל", "פתח", "שער", "הפנימית", "הפונה", "צפונה", "אשר"]


def elder := (words.drop 14).take 3
def prince := TwoPrincesAtTheEasternGate.jaazaniah

def inPassage (p : Person) : Bool :=
  if p = «jaazaniah-son-of-shaphan» then decide ((words.drop 14).take 1 = ["ויאזניהו"]) else
  if p = «shafan» then decide ((words.drop 15).take 2 = ["בן", "שפן"]) else
  false

theorem differentFathers :
    (inPassage «jaazaniah-son-of-shaphan» = true ∧
     inPassage «shafan» = true ∧
     (words.drop 9).take 10 = ["ושבעים", "איש", "מזקני", "[בית]", "ישראל", "ויאזניהו", "בן", "שפן", "עומד", "בתוכם"]) ∧
    (elder[1]? = prince[1]? ∧ elder.drop 2 = ["שפן"] ∧ prince.drop 2 = ["עזר"] ∧ elder.drop 2 ≠ prince.drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem overlapOfGivenNames :
    (inPassage «jaazaniah-son-of-shaphan» = true ∧
     (words.drop 14).take 5 = ["ויאזניהו", "בן", "שפן", "עומד", "בתוכם"]) ∧
    (TheHareInTheBabylonianList.letters (elder.take 1) = 'ו' :: (TheHareInTheBabylonianList.letters (prince.take 1) ++ ['ו'])) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JaazaniahAmongTheElders
