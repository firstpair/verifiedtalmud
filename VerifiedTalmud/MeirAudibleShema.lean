import VerifiedTalmud.Catalog
/-! 20a:2. For an uttered recitation compare the stated emphases only, without inferring a ruling on validity after the fact. Hold the act of recitation fixed and vary attention and audibility independently. -/
namespace Talmud.MeirAudibleShema
open Catalog

def words : List String := ["דתניא", "ר'", "יהודה", "אומר", "משום", "ר\"א", "בן", "עזריה", "הקורא", "את", "שמע", "צריך", "שישמיע", "לאזנו", "שנאמר", "(דברים", "ו,", "ד)", "שמע", "ישראל", "ה'", "אלהינו", "ה'", "אחד", "השמע", "לאזניך", "מה", "שאתה", "מוציא", "מפיך", "ר\"מ", "אומר", "(דברים", "ו,", "ו)", "אשר", "אנכי", "מצוך", "היום", "על", "לבבך", "אחר", "כוונת", "הלב", "הן", "הן", "הדברים"]

def testFor (p : Person) (heard focused : Bool) : Bool := if p = «rabbi-elazar-b-azaryah» then heard else if p = «rabbi-meir» then focused else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 5).take 1 = ["ר\"א"]) else
  if p = «rabbi-meir» then decide ((words.drop 30).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 6 = ["יהודה", "אומר", "משום", "ר\"א", "בן", "עזריה"] ∧
     (words.drop 24).take 6 = ["השמע", "לאזניך", "מה", "שאתה", "מוציא", "מפיך"] ∧
     (words.drop 30).take 2 = ["ר\"מ", "אומר"]) ∧
    (testFor «rabbi-elazar-b-azaryah» h f ≠ testFor «rabbi-meir» h f ↔ h ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (h f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 6 = ["אחר", "כוונת", "הלב", "הן", "הן", "הדברים"]) ∧
    (testFor «rabbi-meir» h f = true ∧ testFor «rabbi-elazar-b-azaryah» h f = false ↔ f = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.MeirAudibleShema
