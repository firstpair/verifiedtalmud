import VerifiedTalmud.Catalog
/-! 16b:19. Count the two words for what filled the bier. The flag marks one who smells them. Rabbi Elazar, who reads the word as kinds, is not linked. -/
namespace Talmud.SpicesAndKinds
open Catalog

def words : List String := ["(דברי", "הימים", "ב", "טז,", "יד)", "ויקברוהו", "בקברותיו", "אשר", "כרה", "לו", "בעיר", "דוד", "וישכיבוהו", "במשכב", "אשר", "מלא", "בשמים", "וזנים", "מאי", "בשמים", "וזנים", "רבי", "אלעזר", "אמר", "זיני", "זיני", "ר'", "שמואל", "בר", "נחמני", "אמר", "בשמים", "שכל", "המריח", "בהן", "בא", "לידי", "זימה"]

abbrev arouses (smelled : Bool) := smelled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 27).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 18).take 3 = ["מאי", "בשמים", "וזנים"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 31).take 7 = ["בשמים", "שכל", "המריח", "בהן", "בא", "לידי", "זימה"]) ∧
    (arouses s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SpicesAndKinds
