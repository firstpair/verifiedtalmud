import VerifiedTalmud.Catalog
/-! 15b:9–10. The first flag chooses Rav’s view, the second records whether the betrothal takes effect. With a sister it never does. A true flag stands for Rav’s view, a false one for Shmuel’s; on Shmuel’s view nothing is returned. -/
namespace Talmud.BetrothingOnesSisterMoney
open Catalog

def paragraph9 : List String := ["והא", "פליגי", "ביה", "חדא", "זימנא", "דאיתמר", "המקדש", "את", "אחותו", "רב", "אמר", "מעות", "חוזרין", "ושמואל", "אמר", "מעות", "מתנה", "רב", "אמר", "מעות", "חוזרין", "אדם", "יודע", "שאין", "קידושין", "תופסין", "באחותו", "וגמר", "ונתן", "לשום", "פקדון", "ונימא", "לה", "לשום", "פקדון", "סבר", "לא", "מקבלה", "מיניה"]
def paragraph10 : List String := ["ושמואל", "אמר", "מעות", "מתנה", "אדם", "יודע", "שאין", "קידושין", "תופסין", "באחותו", "וגמר", "ונתן", "לשום", "מתנה", "ונימא", "לה", "לשום", "מתנה", "כסיפא", "לה", "מילתא"]

def words : List String := paragraph9 ++ paragraph10
abbrev moneyBack (followRav betrothalTakes : Bool) := followRav && !betrothalTakes
def ruling (ravView : Bool) : Person := if ravView then «rav» else «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 4 = ["רב", "אמר", "מעות", "חוזרין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 4 = ["וגמר", "ונתן", "לשום", "פקדון"]) ∧
    (moneyBack true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 49).take 4 = ["וגמר", "ונתן", "לשום", "מתנה"]) ∧
    (ruling true = «rav» ∧ ruling false = «shmuel-(amora)» ∧ moneyBack false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothingOnesSisterMoney
