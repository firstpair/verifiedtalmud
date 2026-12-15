import VerifiedTalmud.Catalog
/-! 42b:4–5. It speaks of a dry birth with no blood. The flags mark the offspring’s head outside the corridor and blood emerging; without either there is no impurity. When the offspring has put its head out of the corridor it counts as born and its mother is impure, with or without blood. Rav Oshaya (written רב אושעיא, the catalog’s rav-hoshaya) states a decree in the same terms. -/
namespace Talmud.DryBirthAndTheHeadOutOfTheCorridor
open Catalog

def paragraph4 : List String := ["הכא", "במאי", "עסקינן", "בלידה", "יבשתא", "לידה", "יבשתא", "מאי", "מטמא", "בפנים", "כבחוץ", "איכא"]
def paragraph5 : List String := ["כגון", "שהוציא", "ולד", "ראשו", "חוץ", "לפרוזדור", "וכדרב", "אושעיא", "דאמר", "רב", "אושעיא", "גזרה", "שמא", "יוציא", "הולד", "ראשו", "חוץ", "לפרוזדור"]

def words : List String := paragraph4 ++ paragraph5
abbrev impure (headOut bloodOut : Bool) : Bool := headOut || bloodOut

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 21).take 2 = ["רב", "אושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 0).take 5 = ["הכא", "במאי", "עסקינן", "בלידה", "יבשתא"]) ∧
    (impure true false = true ∧ impure false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 12).take 6 = ["כגון", "שהוציא", "ולד", "ראשו", "חוץ", "לפרוזדור"]) ∧
    (impure true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DryBirthAndTheHeadOutOfTheCorridor
