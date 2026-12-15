import VerifiedTalmud.Catalog
/-! 62b:3–4. With a vow on one cluster only that cluster is forbidden; a nazirite is forbidden every cluster (modelled with 5 clusters before him). First flag: naziriteship (not a vow); second: abstaining weakens him for work. Only naziriteship forbids all grapes and weakens him, so only there may the master force him. -/
namespace Talmud.ClusterOfGrapesBeforeTheSlave
open Catalog

def paragraph3 : List String := ["מאי", "שנא", "גבי", "נזיר", "דאמר", "רחמנא", "(במדבר", "ל,", "ג)", "לאסור", "איסר", "על", "נפשו", "במי", "שנפשו", "קנויה", "לו", "יצא", "עבד", "שאין", "נפשו", "קנויה", "לו", "אי", "הכי", "אפילו", "גבי", "נדרים", "נמי"]
def paragraph4 : List String := ["אמר", "רב", "ששת", "הכא", "במאי", "עסקינן", "כגון", "שהיה", "אשכול", "של", "ענבים", "מונח", "לפניו", "גבי", "נדרים", "דכי", "מיתסר", "בהאי", "לא", "מיתסר", "באחריני", "לא", "מצי", "כפי", "ליה"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbiddenGrapes (nazir : Bool) (clusters : Nat) : Nat := if nazir then clusters else 1
abbrev masterCanForce (nazir : Bool) (weakens : Bool) : Bool := nazir && weakens

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 30).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 42).take 8 = ["גבי", "נדרים", "דכי", "מיתסר", "בהאי", "לא", "מיתסר", "באחריני"]) ∧
    (forbiddenGrapes false 5 = 1 ∧ forbiddenGrapes true 5 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 37).take 5 = ["אשכול", "של", "ענבים", "מונח", "לפניו"]) ∧
    (masterCanForce true true = true ∧ masterCanForce false w = false ∧ masterCanForce true false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ClusterOfGrapesBeforeTheSlave
