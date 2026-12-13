import VerifiedTalmud.Catalog
/-! 57b:20. The mother contrasts the single altar in her address to Abraham with seven in her own account. Her figure is greater by six. In the mother’s figurative count, seven is the unique multiplier relating the two numbers. The comparison concerns her words. -/
namespace Talmud.SevenAltarsComparison
open Catalog

def words : List String := ["אפקוהו", "למיקטליה", "אמרה", "להו", "אימיה", "יהבוהו", "ניהלי", "ואינשקיה", "פורתא", "אמרה", "לו", "בניי", "לכו", "ואמרו", "לאברהם", "אביכם", "אתה", "עקדת", "מזבח", "אחד", "ואני", "עקדתי", "שבעה", "מזבחות", "אף", "היא", "עלתה", "לגג", "ונפלה", "ומתה", "יצתה", "בת", "קול", "ואמרה", "(תהלים", "קיג,", "ט)", "אם", "הבנים", "שמחה"]

def count (matriarch : Bool) : Nat := if matriarch then 7 else 1

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 14).take 1 = ["לאברהם"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     (words.drop 14).take 10 = ["לאברהם", "אביכם", "אתה", "עקדת", "מזבח", "אחד", "ואני", "עקדתי", "שבעה", "מזבחות"]) ∧
    (count true - count false = 6 ∧ count false < count true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Nat) :
    (inPassage «abraham» = true ∧
     (words.drop 18).take 6 = ["מזבח", "אחד", "ואני", "עקדתי", "שבעה", "מזבחות"]) ∧
    (k * count false = count true ↔ k = 7) := by
  refine ⟨by decide, ?_⟩
  simp [count]

end Talmud.SevenAltarsComparison
