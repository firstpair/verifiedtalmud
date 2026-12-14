import VerifiedTalmud.Catalog
/-! 28a:1. The flags mark the back of the hand and the back of the foot. Rav Adda bar Matna, citing Rav, counts either as an internal wound. The flags mark an internal wound and the option of treatment by a gentile healer. For such wounds Shabbat is desecrated; the model leaves out the gentile alternative. -/
namespace Talmud.BackOfTheHandAsInternal
open Catalog

def words : List String := ["מכה", "של", "חלל", "אין", "מתרפאין", "מהן", "מאי", "בינייהו", "איכא", "בינייהו", "גב", "היד", "וגב", "הרגל", "דאמר", "רב", "אדא", "בר", "מתנה", "אמר", "רב", "גב", "היד", "וגב", "הרגל", "הרי", "הן", "כמכה", "של", "חלל", "ומחללין", "עליהן", "את", "השבת"]

abbrev internal (backOfHand backOfFoot : Bool) := backOfHand || backOfFoot
abbrev desecrate (internalWound gentileHealer : Bool) := internalWound && !gentileHealer

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 15).take 4 = ["רב", "אדא", "בר", "מתנה"]) else
  if p = «rav» then decide ((words.drop 19).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 9 = ["גב", "היד", "וגב", "הרגל", "הרי", "הן", "כמכה", "של", "חלל"]) ∧
    (internal true f = true ∧ internal h true = true ∧ internal false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 4 = ["ומחללין", "עליהן", "את", "השבת"]) ∧
    (desecrate true false = true ∧ desecrate false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BackOfTheHandAsInternal
