import VerifiedTalmud.Catalog
/-! 46b:1–2. The second flag says the man meant the money as a gift. Both views assume he knows the betrothal is void. Rav says he gave a deposit; Shmuel says he gave a gift. -/
namespace Talmud.BetrothingOnesSister
open Catalog

def paragraph1 : List String := ["ושמע", "מינה", "מעות", "בעלמא", "חוזרים"]
def paragraph2 : List String := ["איתמר", "המקדש", "אחותו", "רב", "אמר", "מעות", "חוזרים", "ושמואל", "אמר", "מעות", "מתנה", "רב", "אמר", "מעות", "חוזרים", "אדם", "יודע", "שאין", "קידושין", "תופסין", "באחותו", "וגמר", "ונתן", "לשום", "פקדון", "ולימא", "לה", "לשום", "פקדון", "סבר", "לא", "מקבלה"]

def words : List String := paragraph1 ++ paragraph2
abbrev moneyReturns (knowsInvalid meantAsGift : Bool) := !(knowsInvalid && meantAsGift)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 4 = ["רב", "אמר", "מעות", "חוזרים"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 4 = ["ושמואל", "אמר", "מעות", "מתנה"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["ושמע", "מינה", "מעות", "בעלמא", "חוזרים"]) ∧
    (moneyReturns k false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 10 = ["אדם", "יודע", "שאין", "קידושין", "תופסין", "באחותו", "וגמר", "ונתן", "לשום", "פקדון"]) ∧
    (moneyReturns true g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BetrothingOnesSister
