import VerifiedTalmud.Catalog
/-! 122a:10–12. Hold the hide unprocessed. The alternatives are domestic pig and wild boar. Assume sufficient duration for treading. Apply the general clause to hides initially treated as flesh, prior to Rabbi Yohanan ben Nuri’s distinct classification of the eight creatures. -/
namespace Talmud.WhenProcessingChangesTheStatusOfSkin
open Catalog

def paragraph10 : List String := ["מתני׳", "אלו", "שעורותיהן", "כבשרן", "עור", "האדם", "ועור", "חזיר", "של", "ישוב", "ר'", "יהודה", "אומר", "אף", "עור", "חזיר", "הבר"]
def paragraph11 : List String := ["ועור", "חטרת", "של", "גמל", "הרכה", "ועור", "הראש", "של", "עגל", "הרך", "ועור", "הפרסות", "ועור", "בית", "הבושת", "ועור", "השליל", "ועור", "של", "תחת", "האליה", "ועור", "האנקה", "והכח", "והלטאה", "והחומט", "ר'", "יהודה", "אומר", "הלטאה", "כחולדה"]
def paragraph12 : List String := ["וכולן", "שעבדן", "או", "שהילך", "בהן", "כדי", "עבודה", "טהורין", "חוץ", "מעור", "האדם", "ר'", "יוחנן", "בן", "נורי", "אומר", "שמונה", "שרצים", "יש", "להן", "עורות:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev pigIncluded (domestic judah : Bool) := domestic || judah
abbrev cleared (human tanned trodden : Bool) := !human && (tanned || trodden)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 59).take 4 = ["ר'", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 6).take 4 = ["ועור", "חזיר", "של", "ישוב"] ∧
     (words.drop 10).take 7 = ["ר'", "יהודה", "אומר", "אף", "עור", "חזיר", "הבר"]) ∧
    (pigIncluded d true ≠ pigIncluded d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h t w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 48).take 11 = ["וכולן", "שעבדן", "או", "שהילך", "בהן", "כדי", "עבודה", "טהורין", "חוץ", "מעור", "האדם"] ∧
     (words.drop 59).take 10 = ["ר'", "יוחנן", "בן", "נורי", "אומר", "שמונה", "שרצים", "יש", "להן", "עורות:"]) ∧
    (cleared h t w = true ↔ h = false ∧ (t = true ∨ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> cases w <;> decide

end Talmud.WhenProcessingChangesTheStatusOfSkin
