import VerifiedTalmud.Catalog
/-! 72b:15–16. Under the discussion of Rabbi Yohanan, pregnancy removes the proposed procreation ground. Keep the independent periodic obligation as a separate flag. Test only the two grounds in these paragraphs. The conclusion does not address other possible duties. -/
namespace Talmud.TwoSuccessiveObjectionsToTheWifeCase
open Catalog

def paragraph15 : List String := ["ור'", "יוחנן", "מאי", "שנא", "יבמתו", "דקא", "עביד", "מצוה", "אשתו", "נמי", "קא", "עביד", "מצוה", "באשתו", "מעוברת"]
def paragraph16 : List String := ["והא", "איכא", "שמחת", "עונה", "שלא", "בשעת", "עונתה"]

def words : List String := paragraph15 ++ paragraph16
abbrev grounds63 (pregnant due : Bool) := !pregnant || due

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 7 = ["אשתו", "נמי", "קא", "עביד", "מצוה", "באשתו", "מעוברת"]) ∧
    (grounds63 true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 7 = ["והא", "איכא", "שמחת", "עונה", "שלא", "בשעת", "עונתה"]) ∧
    (grounds63 p d = false ↔ p = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.TwoSuccessiveObjectionsToTheWifeCase
