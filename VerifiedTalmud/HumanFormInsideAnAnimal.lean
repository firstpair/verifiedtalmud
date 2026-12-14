import VerifiedTalmud.Catalog
/-! 23b:4–5. The flags mark that we follow Rabbi Meir and that the form is an animal’s. Then it is a full offspring. Rav Adda bar Ahava, who asks Abaye, is left unnamed because the catalog has two entries for him. The flags mark that the animal was slaughtered and that a pigeon form was found in it. The form is forbidden to eat. -/
namespace Talmud.HumanFormInsideAnAnimal
open Catalog

def paragraph4 : List String := ["בעא", "מיניה", "רב", "אדא", "בר", "אהבה", "מאביי", "לרבי", "מאיר", "דאמר", "בהמה", "במעי", "אשה", "ולד", "מעליא", "הוא", "אדם", "במעי", "בהמה", "מאי", "למאי", "נפקא", "מיניה", "לאשתרויי", "באכילה"]
def paragraph5 : List String := ["ותפשוט", "ליה", "מהא", "דר'", "יוחנן", "דא\"ר", "יוחנן", "השוחט", "את", "הבהמה", "ומצא", "בה", "דמות", "יונה", "אסורה", "באכילה"]

def words : List String := paragraph4 ++ paragraph5
abbrev fullOffspring (meirView animalForm : Bool) : Bool := meirView && animalForm
abbrev forbiddenFetus (slaughtered pigeonForm : Bool) : Bool := slaughtered && pigeonForm

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 1 = ["מאביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["לרבי", "מאיר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["יוחנן", "השוחט"]) else
  false

theorem textualCase (m a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 6 = ["בהמה", "במעי", "אשה", "ולד", "מעליא", "הוא"]) ∧
    (fullOffspring m a = true ↔ m = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

theorem consequence (s p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 6 = ["ומצא", "בה", "דמות", "יונה", "אסורה", "באכילה"]) ∧
    (forbiddenFetus s p = true ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.HumanFormInsideAnAnimal
