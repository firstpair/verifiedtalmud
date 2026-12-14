import VerifiedTalmud.Catalog
/-! 25b:8–9. Measure both along the same road. The advice is to name a farther place. Code Seir as true and Sukkot as false. -/
namespace Talmud.WidenTheRoad
open Catalog

def paragraph8 : List String := ["שאלו", "להיכן", "הולך", "ירחיב", "לו", "את", "הדרך", "כדרך", "שעשה", "יעקב", "אבינו", "לעשו", "הרשע", "דכתיב", "(בראשית", "לג,", "יד)", "עד", "אשר", "אבא", "אל", "אדוני", "שעירה"]
def paragraph9 : List String := ["וכתיב", "(בראשית", "לג,", "יז)", "ויעקב", "נסע", "סכותה"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 9).take 2 = ["יעקב", "אבינו"]) else
  if p = «esau» then decide ((words.drop 11).take 1 = ["לעשו"]) else
  false

theorem textualCase (real stated : Nat) :
    (inPassage «jacob» = true ∧
     inPassage «esau» = true ∧
     (words.drop 3).take 4 = ["ירחיב", "לו", "את", "הדרך"]) ∧
    (real < stated → stated - real > 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (told went : Bool) :
    (inPassage «jacob» = true ∧
     inPassage «esau» = true ∧
     (words.drop 28).take 2 = ["נסע", "סכותה"]) ∧
    ((told = true ∧ went = false) → told ≠ went) := by
  refine ⟨by decide, ?_⟩
  cases told <;> cases went <;> decide

end Talmud.WidenTheRoad
