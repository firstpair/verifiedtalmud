import VerifiedTalmud.Catalog
/-! 50a:8–9. The phrase establishes textual priority in the discussion of damages. It need not imply exclusivity. Record liability and permission separately for the public cavity with a private opening. -/
namespace Talmud.FirstPitAndIndependentPermission
open Catalog

def paragraph8 : List String := ["ואלא", "מאי", "זהו", "בור", "האמור", "בתורה", "דקאמר", "ר'", "ישמעאל", "זהו", "בור", "שפתח", "בו", "הכתוב", "תחלה", "לניזקין"]
def paragraph9 : List String := ["מיתיבי", "החופר", "בור", "ברה\"ר", "ופתחו", "לרה\"י", "פטור", "ואף", "על", "פי", "שאינו", "רשאי", "לעשות", "כן", "לפי", "שאין", "עושין", "חלל", "תחת", "רה\"ר"]

def words : List String := paragraph8 ++ paragraph9
abbrev firstCase := paragraph8.drop 9
abbrev outcome : Bool × Bool := (false,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 7 = ["זהו", "בור", "האמור", "בתורה", "דקאמר", "ר'", "ישמעאל"] ∧
     (words.drop 9).take 7 = ["זהו", "בור", "שפתח", "בו", "הכתוב", "תחלה", "לניזקין"]) ∧
    (firstCase = ["זהו","בור","שפתח","בו","הכתוב","תחלה","לניזקין"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 6 = ["החופר", "בור", "ברה\"ר", "ופתחו", "לרה\"י", "פטור"] ∧
     (words.drop 23).take 7 = ["ואף", "על", "פי", "שאינו", "רשאי", "לעשות", "כן"]) ∧
    (outcome.1 = false ∧ outcome.2 = false ∧ ¬ (outcome.1 = false → outcome.2 = true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstPitAndIndependentPermission
