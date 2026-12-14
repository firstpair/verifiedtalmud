import VerifiedTalmud.Catalog
/-! 57a:1–2. The first flag marks Rabbi Natan’s view, the second measuring by hand rather than by foot. The first tanna has the wine sold in either case. The Gemara notes that Rabbi Natan forbids only the hand; the foot is permitted, and the first tanna permits sale either way. -/
namespace Talmud.MeasuredByHandOrByFoot
open Catalog

def paragraph1 : List String := ["דאי", "משכחנא", "תנא", "דאסר", "כרבי", "נתן", "אוסריניה", "אפי'", "בהנאה", "דתניא", "מדדו", "בין", "ביד", "בין", "ברגל", "ימכר", "ר'", "נתן", "אומר", "ביד", "אסור", "ברגל", "מותר"]
def paragraph2 : List String := ["אימר", "דאמר", "ר'", "נתן", "ביד", "ברגל", "מי", "אמר", "אלא", "דאי", "משכחנא", "תנא", "דשרי", "כר\"ש", "אישרייה", "אפי'", "בשתייה"]

def words : List String := paragraph1 ++ paragraph2
abbrev benefitAllowed (natan byHand : Bool) : Bool := !(natan && byHand)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 17).take 2 = ["נתן", "אומר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 19).take 4 = ["ביד", "אסור", "ברגל", "מותר"]) ∧
    (benefitAllowed true h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 27).take 4 = ["ביד", "ברגל", "מי", "אמר"]) ∧
    (benefitAllowed true false = true ∧ benefitAllowed false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasuredByHandOrByFoot
