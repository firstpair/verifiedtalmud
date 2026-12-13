import VerifiedTalmud.Catalog
/-! 30a:8–10. For the stated vow covering whatever nourishes, either water or salt excludes the example. This assumes the classification given in the answer. Contrast the nourishment test with the five-species requirement reported by Rav and Shmuel. The latter is modeled as a necessary category test only. -/
namespace Talmud.HunaNourishmentScope
open Catalog

def paragraph8 : List String := ["הנודר", "מן", "המזון", "מותר", "במים", "כו':", "מלח", "ומים", "הוא", "דלא", "איקרי", "מזון", "הא", "כל", "מילי", "איקרי", "מזון", "לימא", "תיהוי", "תיובתא", "דרב", "ושמואל", "דרב", "ושמואל", "דאמרי", "תרוייהו", "אין", "מברכין", "בורא", "מיני", "מזונות", "אלא", "על", "חמשת", "המינין", "בלבד"]
def paragraph9 : List String := ["ולא", "אותביניה", "חדא", "זימנא", "לימא", "תיהוי", "תיובתייהו", "נמי", "מהא"]
def paragraph10 : List String := ["אמר", "רב", "הונא", "באומר", "כל", "הזן", "עלי", "מים", "ומלח", "הוא", "דלא", "זייני", "הא", "כל", "מילי", "זייני"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def vow (water salt : Bool) := !(water || salt)
def blessing (grain : Bool) := grain

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 20).take 2 = ["דרב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 1 = ["ושמואל"]) else
  if p = «rav-huna» then decide ((words.drop 46).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 48).take 4 = ["באומר", "כל", "הזן", "עלי"] ∧
     (words.drop 52).take 5 = ["מים", "ומלח", "הוא", "דלא", "זייני"]) ∧
    (vow w s = false ↔ w = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 31).take 5 = ["אלא", "על", "חמשת", "המינין", "בלבד"] ∧
     (words.drop 57).take 4 = ["הא", "כל", "מילי", "זייני"]) ∧
    ((vow w s = true ∧ blessing g = false) ↔ w = false ∧ s = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> cases g <;> decide

end Talmud.HunaNourishmentScope
