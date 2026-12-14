import VerifiedTalmud.Catalog
/-! 99a:6–7. When they are ten handbreadths high and four wide; below that one is exempt. The function tests height and width in handbreadths. The pit and its bank combine to make ten; an example pit six deep with a bank of four counts as ten, while the pit alone does not. -/
namespace Talmud.PitAndBankCombine
open Catalog

def paragraph6 : List String := ["מתני׳", "חולית", "הבור", "והסלע", "שהן", "גבוהין", "עשרה", "ורחבן", "ארבעה", "הנוטל", "מהן", "והנותן", "על", "גבן", "חייב", "פחות", "מכן", "פטור:"]
def paragraph7 : List String := ["גמ׳", "למה", "לי", "למיתני", "חולית", "הבור", "והסלע", "ליתני", "הבור", "והסלע", "מסייע", "ליה", "לרבי", "יוחנן", "דאמר", "ר'", "יוחנן", "בור", "וחוליתה", "מצטרפין", "לעשרה", "תניא", "נמי", "הכי", "בור", "ברה\"ר", "עמוקה", "י'", "ורחבה", "ארבעה", "אין", "ממלאין", "הימנה", "בשבת"]

def words : List String := paragraph6 ++ paragraph7
abbrev privateDomain (height width : Nat) : Bool := 10 ≤ height && 4 ≤ width
abbrev combined (depth bank : Nat) : Nat := depth + bank

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["שהן", "גבוהין", "עשרה", "ורחבן", "ארבעה"]) ∧
    (privateDomain 10 4 = true ∧ privateDomain 9 4 = false ∧ privateDomain 10 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 4 = ["בור", "וחוליתה", "מצטרפין", "לעשרה"]) ∧
    (privateDomain (combined 6 4) 4 = true ∧ privateDomain 6 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PitAndBankCombine
