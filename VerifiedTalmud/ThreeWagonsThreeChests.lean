import VerifiedTalmud.Catalog
/-! 84a:1–2. Three kinds. Three kinds. -/
namespace Talmud.ThreeWagonsThreeChests
open Catalog

def paragraph1 : List String := ["ולחנניא", "טילטול", "על", "ידי", "שוורים", "שמיה", "טילטול", "(אין)", "דתנן", "שלש", "עגלות", "הן", "עשויה", "כקתידרא", "טמאה", "מדרס", "כמטה", "טמאה", "טמא", "מת", "של", "אבנים", "טהורה", "מכלום", "ואמר", "ר'", "יוחנן", "ואם", "יש", "בה", "בית", "קבול", "רמונים", "טמאה", "טמא", "מת"]
def paragraph2 : List String := ["שלש", "תיבות", "הן", "תיבה", "שפתחה", "מצדה", "טמאה", "מדרס", "מלמעלה", "טמאה", "טמא", "מת", "והבאה", "במדה", "טהורה", "מכלום"]

def words : List String := paragraph1 ++ paragraph2
abbrev kinds4064 : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 3 = ["ואמר", "ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 3 = ["שלש", "עגלות", "הן"]) ∧
    (kinds4064 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 3 = ["שלש", "תיבות", "הן"]) ∧
    (kinds4064 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeWagonsThreeChests
