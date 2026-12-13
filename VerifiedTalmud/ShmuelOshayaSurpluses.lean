import VerifiedTalmud.Catalog
/-! 108a:7–8. Use the order in Shmuel and Rabbi Oshaya’s lists. Delete the high priest’s tenth from one and the birds from the other. The meal offering moves position but remains on both lists. The two unique kinds account for all membership differences. -/
namespace Talmud.ShmuelOshayaSurpluses
open Catalog

def paragraph7 : List String := ["ושמואל", "אמר", "כנגד", "מותר", "חטאת", "ומותר", "אשם", "ומותר", "אשם", "נזיר", "ומותר", "אשם", "מצורע", "ומותר", "מנחת", "חוטא", "ומותר", "עשירית", "האיפה", "של", "כהן", "גדול"]
def paragraph8 : List String := ["ור'", "אושעיא", "אמר", "כנגד", "מותר", "חטאת", "ומותר", "אשם", "ומותר", "אשם", "נזיר", "ומותר", "אשם", "מצורע", "ומותר", "קינין", "ומותר", "מנחת", "חוטא"]

def words : List String := paragraph7 ++ paragraph8
inductive Kind where
  | sin | guilt | nazir | leper | meal | tenth | birds
  deriving DecidableEq, Repr
open Kind
def firstList := [sin,guilt,nazir,leper,meal,tenth]
def secondList := [sin,guilt,nazir,leper,birds,meal]

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 23).take 1 = ["אושעיא"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 13).take 9 = ["ומותר", "מנחת", "חוטא", "ומותר", "עשירית", "האיפה", "של", "כהן", "גדול"] ∧
     (words.drop 36).take 5 = ["ומותר", "קינין", "ומותר", "מנחת", "חוטא"]) ∧
    (firstList.erase tenth = secondList.erase birds ∧ firstList ≠ secondList) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Kind) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 3).take 4 = ["מותר", "חטאת", "ומותר", "אשם"] ∧
     (words.drop 10).take 3 = ["ומותר", "אשם", "מצורע"] ∧
     (words.drop 36).take 2 = ["ומותר", "קינין"]) ∧
    (¬ (k ∈ firstList ↔ k ∈ secondList) ↔ k = tenth ∨ k = birds) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ShmuelOshayaSurpluses
