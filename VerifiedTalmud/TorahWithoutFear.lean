import VerifiedTalmud.Catalog
/-! 72b:11. The flags record engagement in Torah and fear of Heaven. Either lack of study or the presence of fear removes a person from the description. -/
namespace Talmud.TorahWithoutFear
open Catalog

def words : List String := ["אמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "מאי", "דכתיב", "(משלי", "יז,", "טז)", "למה", "זה", "מחיר", "ביד", "כסיל", "לקנות", "חכמה", "ולב", "אין", "אוי", "להם", "לשונאיהן", "של", "תלמידי", "חכמים", "שעוסקין", "בתורה", "ואין", "בהן", "יראת", "שמים"]

abbrev woe (study fear : Bool) := study && !fear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 7).take 1 = ["יונתן"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 28).take 6 = ["שעוסקין", "בתורה", "ואין", "בהן", "יראת", "שמים"]) ∧
    (woe s f = true ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 20).take 2 = ["ולב", "אין"]) ∧
    (woe s f = false ↔ s = false ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.TorahWithoutFear
