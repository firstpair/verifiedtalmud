import VerifiedTalmud.Catalog
/-! 32a:8–9. The flags mark drinking and anointing with terumah oil. Mar Zutra applies it to anointing. Drinking is already included in eating, so the verse serves to treat anointing like drinking. -/
namespace Talmud.AnointingLikeDrinking
open Catalog

def paragraph8 : List String := ["אמר", "מר", "זוטרא", "לא", "נצרכה", "אלא", "לסוכה", "שמן", "של", "תרומה", "דתניא", "(ויקרא", "כב,", "טו)", "ולא", "יחללו", "את", "קדשי", "בני", "ישראל", "אשר", "ירימו", "לה'", "לרבות", "את", "הסך", "ואת", "השותה"]
def paragraph9 : List String := ["שותה", "למה", "לי", "קרא", "שתיה", "בכלל", "אכילה", "אלא", "לרבות", "את", "הסך", "כשותה", "ואיבעית", "אימא", "מהכא", "(תהלים", "קט,", "יח)", "ותבא", "כמים", "בקרבו", "וכשמן", "בעצמותיו"]

def words : List String := paragraph8 ++ paragraph9
abbrev profanes (drinks anoints : Bool) := drinks || anoints

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (d a : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 23).take 5 = ["לרבות", "את", "הסך", "ואת", "השותה"]) ∧
    (profanes d a = false ↔ d = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 35).take 5 = ["אלא", "לרבות", "את", "הסך", "כשותה"]) ∧
    (profanes false true = true ∧ profanes d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AnointingLikeDrinking
